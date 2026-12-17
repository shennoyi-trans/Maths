"""Audit both square-root statements and replay their module in a fresh kernel."""
import json
import os
import re
from pathlib import Path

from replay_scheduled_crossing import ALLOWED, BIN, BUILD, FORMAL, RESULTS, closure, digest, execute, write_json


TARGET = "certificates.SquareRootWidth"
ROOTS = ["ElevenTwenty.SquareRoot.AllOrderSAT.lower_bound", "ElevenTwenty.SquareRoot.counting"]


def main():
    audit = FORMAL / ".lake/family-check/SquareRootAudit.lean"
    audit.parent.mkdir(parents=True, exist_ok=True)
    commands = "".join(f"\n#auditLocal {root}\n#print axioms {root}\n" for root in ROOTS)
    audit.write_text(f"import {TARGET}\n" + (FORMAL / "FamilyAudit.lean").read_text(encoding="utf8") + commands,
                     encoding="utf8")
    modules = closure(TARGET)
    files = modules | {audit.relative_to(FORMAL), *(Path(s) for s in (
        "check_square_root.py", "FamilyAudit.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json",
        "replay_physical.py", "replay_scheduled_crossing.py"))}
    sources = {s.as_posix(): digest(FORMAL / s) for s in sorted(files)}
    images = {s.as_posix(): digest(BUILD / s.with_suffix(".olean")) for s in sorted(modules)}
    result = {"complete": False, "target": TARGET, "sources": sources, "project_oleans": images, "roots": {}}
    receipt = RESULTS / "square_root_width_kernel_receipt.json"
    write_json(receipt, result)
    env = {**os.environ, "PATH": str(BIN)+os.pathsep+os.environ["PATH"], "LEAN_ABORT_ON_PANIC": "1"}
    try:
        output = execute(["lean", "-j1", audit.relative_to(FORMAL).as_posix()], env)["output"]
        # FamilyAudit first audits the fixed 11/20 contract as a control.
        rows = re.findall(r"THEOREM_CLOSURE (\[[^\r\n]*\])", output)
        if len(rows) != 3:
            raise RuntimeError("Unexpected number of proof closures")
        for root, row in zip(ROOTS, rows[1:], strict=True):
            deps = json.loads(row)
            match = re.search(r"'"+re.escape(root)+r"' depends on axioms:\s*\[([^\]]*)\]", output)
            axioms = match[1].split(", ") if match else []
            need = {"SquareRoot.rank_bound", "RootSizes.exact_density", "BalancedCycleTail.bound",
                    "PhysicalChildArray.slice", "RootCallRegime.schedule"}
            if root == ROOTS[1]:
                need.update({"SATPortContraction.all_entries", "PrecisionMonotone.dimension", "CNFSize.padded",
                             "PacketLoad.exact_load", "PacketLoad.exact_packets", "SignedClauseRead.physical"})
            if set(axioms) != ALLOWED or root not in deps or not {"ElevenTwenty."+s for s in need}.issubset(deps):
                raise RuntimeError("Missing construction or disallowed axiom in "+root)
            result["roots"][root] = {"axioms": axioms, "project_dependencies": deps}
        write_json(receipt, result)
        result["replay"] = execute(["leanchecker", "--fresh", "--verbose", TARGET], env)
        if any(digest(FORMAL / s) != h for s, h in sources.items()) or any(
                digest(BUILD / Path(s).with_suffix(".olean")) != h for s, h in images.items()):
            raise RuntimeError("Proof inputs changed during replay")
        result["complete"] = True
    finally:
        write_json(receipt, result)


if __name__ == "__main__":
    main()
