"""Build the pinned external dependencies in a separate, source-only checkout."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from replay_scheduled_crossing import BIN, FORMAL, RESULTS, closure, digest, write_json


def run(args, cwd, env, log):
    print(" ".join(map(str, args[:5])), flush=True)
    with log.open("ab") as stream:
        result = subprocess.run(args, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f"{args[0]} exited {result.returncode}. See {log}")


def imported_packages(roots):
    modules = set()
    for root in roots:
        for path in closure(root):
            code = (FORMAL / path).read_text(encoding="utf8")
            for imports in re.findall(r"^(?:(?:public|meta|all)\s+)*import[ \t]+([^\n]+)", code, re.M):
                for name in imports.partition("--")[0].split():
                    if name.split(".")[0] not in {"certificates", "ElevenTwenty", "Lean", "Std", "Init", "Lake"}:
                        modules.add(name)
    return sorted(modules)


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("--root", action="append", required=True)
    args = cli.parse_args()
    modules = imported_packages(args.root)
    if not modules:
        raise RuntimeError("Empty external import closure")
    manifest = FORMAL / "lake-manifest.json"
    lock = digest(manifest)
    top = FORMAL / ".lake" / "isolated-source" / lock[:16]
    top.mkdir(parents=True, exist_ok=True)
    log = top / "build.log"
    env = {key: val for key, val in os.environ.items() if key not in
           {"LEAN_PATH", "LEAN_SRC_PATH", "LAKE_PACKAGES_DIR", "LAKE_CACHE_DIR", "LEAN_SYSROOT"}}
    env.update(PATH=str(BIN) + os.pathsep + env["PATH"], LEAN_ABORT_ON_PANIC="1", LEAN_NUM_THREADS="2",
               MATHLIB_NO_CACHE_ON_UPDATE="1", LAKE_CACHE_DIR=str(top / ".empty-cache"))
    marker = top / "source-only.json"
    metadata = {"lock_sha256": lock, "lean_sha256": digest(BIN / "lean.exe"),
                "lake_sha256": digest(BIN / "lake.exe")}
    if marker.exists():
        if json.loads(marker.read_text()) != metadata:
            raise RuntimeError("Isolated build identity changed")
    else:
        if any(top.iterdir()):
            raise RuntimeError("New checkout must start in an empty directory")
        write_json(marker, metadata)
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        shutil.copyfile(FORMAL / name, top / name)
    packages = top / ".lake" / "packages"
    packages.mkdir(parents=True, exist_ok=True)
    revisions = {}
    for package in json.loads(manifest.read_text())["packages"]:
        name, rev = package["name"], package["rev"]
        out = packages / name
        if not out.exists():
            src = FORMAL / ".lake" / "packages" / name
            run(["git", "clone", "--quiet", "--no-checkout", "--no-hardlinks", str(src), str(out)], top, env, log)
            run(["git", "checkout", "--quiet", "--detach", rev], out, env, log)
            run(["git", "remote", "set-url", "origin", package["url"]], out, env, log)
            if (out / ".lake" / "build").exists():
                raise RuntimeError(f"Checkout supplied prebuilt files for {name}")
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=out, text=True).strip()
        if head != rev or subprocess.check_output(["git", "status", "--porcelain", "-uno"], cwd=out):
            raise RuntimeError(f"Dirty or mismatched dependency {name}")
        revisions[name] = head
    receipt = RESULTS / "isolated_external_build.json"
    data = {**metadata, "roots": args.root, "direct_external_imports": modules, "revisions": revisions,
            "complete": False, "main_theorem_verified": False}
    write_json(receipt, data)
    run([str(BIN / "lake.exe"), "--no-cache", "--fail-fast", "build",
         *(f"+{module}:olean" for module in modules)], top, env, log)
    images = {}
    for checkout in sorted(packages.iterdir()):
        lib = checkout / ".lake" / "build" / "lib" / "lean"
        for path in sorted(lib.rglob("*.olean")):
            images[path.relative_to(packages).as_posix()] = digest(path)
    built = {path.split("/.lake/build/lib/lean/")[1] for path in images}
    if any(name.replace(".", "/") + ".olean" not in built for name in modules):
        raise RuntimeError("Missing imported module artifact")
    data.update(complete=True, olean_count=len(images), olean_sha256=images, log_sha256=digest(log))
    write_json(receipt, data)
    print(f"Built {len(images)} pinned dependency modules from source.", flush=True)


if __name__ == "__main__":
    main()
