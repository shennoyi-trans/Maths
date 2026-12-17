"""Check the independent machine contract, term dependencies and fresh kernel replay."""
import json
import os
from pathlib import Path
import re

from replay_scheduled_crossing import ALLOWED, BIN, BUILD, FORMAL, RESULTS, closure, digest, execute, write_json

TARGET = "certificates.AllOrderSAT"
CONTRACT = "dd6333e1e901eeb2e1600980df1e2a40e027b1faeab454575036d5ab679a27ae"


def main():
    data = {"complete": False, "target": TARGET, "isolated_external_build_verified": False}
    receipt = RESULTS / "all_order_kernel_receipt.json"
    write_json(receipt, data)
    paths = sorted(closure(TARGET))
    sources = paths + [Path(x) for x in ("FamilyAudit.lean", "check_all_order.py", "replay_scheduled_crossing.py",
                                         "replay_physical.py", "lean-toolchain", "lake-manifest.json", "lakefile.toml")]
    pins = {p.as_posix(): digest(FORMAL / p) for p in sources}
    if pins["certificates/OriginalChildStatement.lean"] != CONTRACT:
        raise RuntimeError("Independent paper contract changed")
    env = {**os.environ, "PATH": str(BIN) + os.pathsep + os.environ["PATH"], "LEAN_ABORT_ON_PANIC": "1"}
    images = {p.as_posix(): digest(BUILD / p.with_suffix(".olean")) for p in paths}
    try:
        audit = execute(["lean", "-j1", "FamilyAudit.lean"], env)
        output = audit["output"]
        root = "ElevenTwenty.AllOrderSAT.lower_bound"
        result = re.search(r"'"+re.escape(root)+r"' depends on axioms:\s*\[([^\]]*)\]", output)
        axs = set(result[1].split(", "))
        if axs - ALLOWED:
            raise RuntimeError("Unexpected main axiom")
        deps = json.loads(re.search(r"THEOREM_CLOSURE (\[[^\r\n]+\])", output)[1])
        data.update(sources=pins, project_oleans=images, actual_project_dependencies=deps,
                    axioms=sorted(axs), root=root, checked_constants=int(re.search(
                        r"CHECKED_DECLARATIONS (\d+)", output)[1]), contract_sha256=CONTRACT)
        write_json(receipt, data)
        data["fresh_replay"] = execute(["leanchecker", "--fresh", "--verbose", TARGET], env)
        if any(digest(FORMAL / p) != h for p, h in pins.items()) or any(
                digest(BUILD / Path(p).with_suffix(".olean")) != h for p, h in images.items()):
            raise RuntimeError("Inputs changed during audit")
        data["complete"] = True
    except Exception as exc:
        data["error"] = str(exc)
        raise
    finally:
        write_json(receipt, data)


if __name__ == "__main__":
    main()
