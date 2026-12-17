"""Replay the concrete CNF counting precision, raw port contraction and exact loads."""
import json
import os
from pathlib import Path
import re

from replay_scheduled_crossing import ALLOWED, BIN, BUILD, FORMAL, RESULTS, closure, digest, execute, write_json


def main():
    target = "certificates.CountingSATWidth"
    root = "ElevenTwenty.CountingSATWidth.installed"
    audit = FORMAL / ".lake/family-check/CountingAudit.lean"
    audit.parent.mkdir(parents=True, exist_ok=True)
    audit.write_text((FORMAL / "FamilyAudit.lean").read_text(encoding="utf8").replace(
        "import Lean", "import Lean\nimport certificates.CountingSATWidth") +
        f"\n#auditLocal {root}\n#print axioms {root}\n", encoding="utf8")
    inputs = closure(target) | closure("certificates.AllOrderSAT")
    paths = inputs | {Path(n) for n in ("FamilyAudit.lean", "check_counting_width.py", "lean-toolchain",
                                        "lake-manifest.json", "lakefile.toml", "replay_physical.py",
                                        "replay_scheduled_crossing.py")}
    paths.add(audit.relative_to(FORMAL))
    sources = {p.as_posix(): digest(FORMAL / p) for p in sorted(paths)}
    images = {p.as_posix(): digest(BUILD / p.with_suffix(".olean")) for p in sorted(inputs)}
    env = {**os.environ, "PATH": str(BIN)+os.pathsep+os.environ["PATH"], "LEAN_ABORT_ON_PANIC": "1"}
    receipt = RESULTS / "counting_width_kernel_receipt.json"
    data = {"complete": False, "target": target, "root": root, "sources": sources, "project_oleans": images}
    write_json(receipt, data)
    try:
        output = execute(["lean", "-j1", audit.relative_to(FORMAL).as_posix()], env)["output"]
        deps = json.loads(re.findall(r"THEOREM_CLOSURE (\[[^\r\n]+\])", output)[-1])
        need = ["SATPortContraction.all_entries", "PrecisionMonotone.dimension", "CNFSize.padded",
                "PacketLoad.exact_load", "PacketLoad.exact_packets", "SignedClauseRead.physical"]
        if not {"ElevenTwenty."+n for n in need}.issubset(deps):
            raise RuntimeError("Missing concrete source bridge in the proof term")
        axs = re.search(r"'"+re.escape(root)+r"' depends on axioms:\s*\[([^\]]*)\]", output)[1].split(", ")
        if set(axs)-ALLOWED:
            raise RuntimeError(f"Unexpected axioms {axs}")
        data.update(actual_project_dependencies=deps, axioms=axs)
        write_json(receipt, data)
        data["replay"] = execute(["leanchecker", "--fresh", "--verbose", target], env)
        if any(digest(FORMAL / p) != h for p, h in sources.items()) or any(
                digest(BUILD / Path(p).with_suffix(".olean")) != h for p, h in images.items()):
            raise RuntimeError("Changed proof inputs")
        data["complete"] = True
    except Exception as exc:
        data["error"] = str(exc)
        raise
    finally:
        write_json(receipt, data)


if __name__ == "__main__":
    main()
