"""Compare all four theorem closures from the locked source build with ordinary replay."""
import json
import os
from pathlib import Path
import re
import subprocess

from replay_scheduled_crossing import ALLOWED, BIN, FORMAL, RESULTS, digest, write_json


def read(name):
    return json.loads((RESULTS / (name + ".json")).read_bytes())


def compare():
    isolated = read("isolated_all_order")
    external = read("isolated_external_build")
    directory = FORMAL / ".lake/isolated-source" / external["lock_sha256"][:16]
    objects = directory / Path(isolated["source_directory"]).name / "objects"
    libdirs = [p / ".lake/build/lib/lean" for p in sorted((directory / ".lake/packages").iterdir())]
    ordinary = read("square_root_width_kernel_receipt")
    audit = Path(".lake/family-check/SquareRootAudit.lean")
    if digest(FORMAL / audit) != ordinary["sources"][audit.as_posix()]:
        raise ValueError("The audit input differs from the ordinary build")
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "LAKE_"))}
    env.update(LEAN_PATH=os.pathsep.join(map(str, [objects, *libdirs])), LEAN_ABORT_ON_PANIC="1")
    check = subprocess.run([BIN / "lean.exe", "-j1", audit], cwd=FORMAL, env=env,
                           capture_output=True, check=True)
    output = (check.stdout + check.stderr).decode("utf8")
    roots = ("ElevenTwenty.SquareRoot.AllOrderSAT.lower_bound", "ElevenTwenty.SquareRoot.counting")
    rows = [json.loads(s) for s in re.findall(r"THEOREM_CLOSURE (\[[^\r\n]+\])", output)]
    for root, row in zip(("ElevenTwenty.AllOrderSAT.lower_bound", *roots), rows, strict=True):
        if root in roots:
            expected = ordinary["roots"][root]
        else:
            expected = isolated["theorem_audits"][root]
        axioms = re.search(r"'" + re.escape(root) + r"' depends on axioms:\s*\[([^\]]*)\]", output)
        if (not axioms or set(axioms[1].split(", ")) != ALLOWED or set(expected["axioms"]) != ALLOWED
                or row != expected["project_dependencies"]):
            raise ValueError(root)
    used = {n for root in roots for n in ordinary["roots"][root]["project_dependencies"]}
    for name in ("all_order_kernel_receipt", "counting_width_kernel_receipt"):
        proof = read(name)
        row = isolated["theorem_audits"][proof["root"]]
        if not (row["project_dependencies"] == proof["actual_project_dependencies"]
                and set(row["axioms"]) == set(proof["axioms"]) == ALLOWED):
            raise ValueError(proof["root"])
        used.update(row["project_dependencies"])
    (RESULTS / "isolated_square_root_audit.log").write_bytes(check.stdout + check.stderr)
    index = subprocess.run([BIN / "lean.exe", "-j1", "tools/WidthLocations.lean"], cwd=FORMAL,
                           env=env, capture_output=True, encoding="utf8", check=True)
    source_rows = json.loads(re.search(r"^SOURCE_INDEX (.+)$", index.stdout, re.M)[1])
    locations = {}
    for name, (module, line) in source_rows:
        if name in used:
            source = module.replace(".", "/") + ".lean"
            if source not in isolated["sources"]:
                raise ValueError(f"No pinned source for {name}")
            locations[name] = {"file": "formal/" + source, "line": line}
    if set(locations) != used:
        raise ValueError("Incomplete source index")
    write_json(RESULTS / "width_dependency_locations.json", dict(sorted(locations.items())))
    print(f"All four sorted dependency lists and axiom sets agree. Located {len(used)} declarations.")


if __name__ == "__main__":
    compare()
