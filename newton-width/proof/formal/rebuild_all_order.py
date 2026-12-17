"""Rebuild the project from sources against the independently built locked packages."""
import argparse
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

from replay_scheduled_crossing import ALLOWED, BIN, FORMAL, RESULTS, digest, write_json


TARGET = "certificates.AllOrderSAT"
THEOREM = "ElevenTwenty.AllOrderSAT.lower_bound"
COUNTING = "ElevenTwenty.CountingSATWidth.installed"
CONTRACT = Path("certificates/OriginalChildStatement.lean")


def build(wait):
    receipt = RESULTS / "isolated_all_order.json"
    external = RESULTS / "isolated_external_build.json"
    data = {"complete": False, "target": TARGET, "theorem": THEOREM}
    write_json(receipt, data)
    while True:
        dependencies = json.loads(external.read_text(encoding="utf8"))
        if dependencies["complete"]:
            break
        if not wait:
            raise RuntimeError("Run isolated_sources.py first or pass --wait-for-packages")
        time.sleep(45)
    lock = digest(FORMAL / "lake-manifest.json")
    if dependencies["lock_sha256"] != lock or dependencies["lean_sha256"] != digest(BIN / "lean.exe"):
        raise RuntimeError("Mismatched source-build receipt")
    top = FORMAL / ".lake" / "isolated-source" / lock[:16]
    packages = top / ".lake/packages"
    for name, rev in dependencies["revisions"].items():
        checkout = packages / name
        if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checkout, text=True).strip() != rev:
            raise RuntimeError(f"Unexpected checkout of {name}")
        if subprocess.check_output(["git", "status", "--porcelain", "-uno"], cwd=checkout):
            raise RuntimeError(f"Modified dependency source in {name}")
    for relative, pinned in dependencies["olean_sha256"].items():
        if digest(packages / relative) != pinned:
            raise RuntimeError(f"Dependency image changed: {relative}")
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN_") and not k.startswith("LAKE_")}
    env.update(PATH=str(BIN) + os.pathsep + env["PATH"], LEAN_ABORT_ON_PANIC="1", LEAN_NUM_THREADS="2",
               LAKE_CACHE_DIR=str(top / ".empty-cache"), MATHLIB_NO_CACHE_ON_UPDATE="1")
    paths = [FORMAL / "AllOrder.lean", FORMAL / "ElevenTwenty.lean", *(FORMAL / "ElevenTwenty").glob("*.lean"),
             *(FORMAL / "certificates").glob("*.lean")]
    sources = {".".join(p.relative_to(FORMAL).with_suffix("").parts): p for p in sorted(paths)}
    # Read each file once. Project libraries include exploratory modules for the full axiom audit.
    graph = {}
    packages_needed = set()
    for name, path in sources.items():
        imports = re.findall(r"^(?:(?:public|all|meta)\s+)*import[ \t]+([^\n]+)", path.read_text(encoding="utf8"), re.M)
        deps = {d for line in imports for d in line.partition("--")[0].split()}
        graph[name] = sorted(deps.intersection(sources))
        packages_needed.update(d for d in deps if d.split(".")[0] not in {"Init", "Std", "Lake", "Lean"} and d not in sources)
    pins = {p.relative_to(FORMAL).as_posix(): digest(p) for p in sources.values()}
    for p in [FORMAL / "FamilyAudit.lean", FORMAL / "lean-toolchain", FORMAL / "lake-manifest.json",
              Path(__file__).resolve(), FORMAL / "isolated_sources.py", FORMAL / "replay_physical.py",
              FORMAL / "replay_scheduled_crossing.py"]:
        pins[p.relative_to(FORMAL).as_posix()] = digest(p)
    identity = sha256(json.dumps(pins, sort_keys=True).encode()).hexdigest()
    work = top / ("project-" + identity[:16])
    obj = work / "objects"
    obj.mkdir(parents=True, exist_ok=True)
    log = work / "commands.log"
    extra = sorted(packages_needed - set(dependencies["direct_external_imports"]))
    if extra:
        with log.open("ab") as out:
            subprocess.run([BIN / "lake.exe", "--no-cache", "--fail-fast", "build", *("+" + d + ":olean" for d in extra)],
                           cwd=top, env=env, check=True, stdout=out, stderr=subprocess.STDOUT)
    libs = [p / ".lake/build/lib/lean" for p in sorted(packages.iterdir())]
    env["LEAN_PATH"] = os.pathsep.join(map(str, [obj, *libs]))
    images = {}
    for lib in libs:
        for image in lib.rglob("*.olean"):
            images[image.relative_to(packages).as_posix()] = digest(image)
    image_key = sha256(json.dumps(images, sort_keys=True).encode()).hexdigest()
    data.update(sources=pins, dependency_receipt=digest(external), package_images=images,
                tools={tool: digest(BIN / tool) for tool in ["lean.exe", "lake.exe", "leanchecker.exe"]},
                additional_imports=extra, source_directory=str(work))
    write_json(receipt, data)

    def invoke(args):
        with log.open("a", encoding="utf8") as out:
            print(" ".join(map(str, args)), file=out)
        p = subprocess.run(args, cwd=work, env=env, capture_output=True, encoding="utf8")
        output = p.stdout + p.stderr
        with log.open("a", encoding="utf8") as out:
            out.write(output)
        if p.returncode or re.search(r"(?:^|\n).*?(?:error:|error\(|sorryAx|uncaught exception)", output):
            raise RuntimeError(f"Failed: {args[-1]}\n{output[-2500:]}")
        return output

    verified = {}
    for name in TopologicalSorter(graph).static_order():
        rel = sources[name].relative_to(FORMAL)
        dest = work / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(sources[name], dest)
        if digest(dest) != pins[rel.as_posix()]:
            raise RuntimeError(f"Unstable source {rel}")
        image = obj / rel.with_suffix(".olean")
        image.parent.mkdir(parents=True, exist_ok=True)
        marker = image.with_suffix(".checked.json")
        key = {"package_sha256": image_key, "project": {d: verified[d] for d in graph[name]}}
        prev = json.loads(marker.read_text()) if marker.is_file() else {}
        if not image.is_file() or prev.get("imports") != key or prev.get("sha256") != digest(image):
            print("Building " + name, flush=True)
            invoke([BIN / "lean.exe", "-j1", "-o", image, rel])
            write_json(marker, {"imports": key, "sha256": digest(image)})
        verified[name] = digest(image)

    audit = (FORMAL / "FamilyAudit.lean").read_text(encoding="utf8")
    used = {d for ds in graph.values() for d in ds}
    roots = sorted(set(graph) - used)
    full = work / "AllProjectModules.lean"
    full.write_text("".join("import " + m + "\n" for m in roots), encoding="utf8")
    invoke([BIN / "lean.exe", "-j1", "-o", obj / "AllProjectModules.olean", full.name])
    (work / "FamilyAudit.lean").write_text("import AllProjectModules\n" + audit
        + f"\n#auditLocal {COUNTING}\n#print axioms {COUNTING}\n", encoding="utf8")
    output = invoke([BIN / "lean.exe", "-j1", "FamilyAudit.lean"])
    closures = re.findall(r"THEOREM_CLOSURE (\[[^\r\n]+\])", output)
    theorem_audits = {}
    for theorem, declarations in zip((THEOREM, COUNTING), closures, strict=True):
        matched = re.search(r"'"+re.escape(theorem)+r"' depends on axioms:\s*\[([^\]]*)\]", output)
        if not matched or set(matched[1].split(", ")) - ALLOWED:
            raise RuntimeError(f"Missing or unapproved root axiom audit for {theorem}")
        reachable = json.loads(declarations)
        if theorem not in reachable:
            raise RuntimeError(f"Closure does not contain its root {theorem}")
        theorem_audits[theorem] = {"axioms": matched[1].split(", "), "project_dependencies": reachable}
    data.update(checked_declarations=int(re.search(r"CHECKED_DECLARATIONS (\d+)", output)[1]),
                transitive_declarations=theorem_audits[THEOREM]["project_dependencies"],
                axioms=theorem_audits[THEOREM]["axioms"], theorem_audits=theorem_audits, project_images=verified,
                contract_sha256=pins[CONTRACT.as_posix()])
    write_json(receipt, data)
    data["fresh_replays"] = {}
    for name in [TARGET, "AllProjectModules"]:
        out = invoke([BIN / "leanchecker.exe", "--fresh", "--verbose", name])
        data["fresh_replays"][name] = {"args": ["leanchecker", "--fresh", "--verbose", name],
                                      "output": out, "exit_code": 0}
        write_json(receipt, data)
    if any(digest(FORMAL / p) != h for p, h in pins.items()) or any(
            digest(packages / p) != h for p, h in images.items()) or any(
            digest(obj / sources[n].relative_to(FORMAL).with_suffix(".olean")) != h for n, h in verified.items()):
        raise RuntimeError("Sources or images changed during verification")
    data.update(complete=True, main_theorem_verified=True, log_sha256=digest(log))
    write_json(receipt, data)
    print(f"Verified {THEOREM} and {len(verified)} project modules", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--wait-for-packages", action="store_true")
    build(parser.parse_args().wait_for_packages)
