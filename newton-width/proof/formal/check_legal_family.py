"""Recompile the final packet contract and independently replay its kernel closure."""
from pathlib import Path
import os
import re
import time

from replay_scheduled_crossing import ALLOWED, BIN, BUILD, FORMAL, RESULTS, closure, digest, execute, write_json


def main():
    target = "certificates.LegalFamily"
    paths = sorted(closure(target))
    names = ["Packetwise", "PhysicalChildArray", "PhysicalArrayWidth", "LegalFamily"]
    receipt = RESULTS / "legal_family_kernel_receipt.json"
    env = {**os.environ, "PATH": str(BIN) + os.pathsep + os.environ["PATH"], "LEAN_ABORT_ON_PANIC": "1"}
    audit = FORMAL / ".lake" / "family-check" / "AuditFamily.lean"
    audit.parent.mkdir(parents=True, exist_ok=True)
    audited = ["LegalFamily.installed", "PhysicalArrayWidth.installed", "Packetwise.zero",
               "PacketExpansion.expansion", "EveryNewtonWeight.coefficient_weight", "SignedClauseRead.physical",
               "RootCNF.distinct", "RootCNF.shared_label", "ClauseSockets.once", "PhysicalChildArray.slice"]
    audit.write_text("import certificates.LegalFamily\nexample : ElevenTwenty.LegalFamily.Claim := "
                     "ElevenTwenty.LegalFamily.installed\n" +
                     "".join(f"#print axioms ElevenTwenty.{n}\n" for n in audited), encoding="utf8")
    inputs = [FORMAL / path for path in paths] + [audit, Path(__file__).resolve()] + [
        FORMAL / n for n in ("lake-manifest.json", "lakefile.toml", "lean-toolchain", "replay_scheduled_crossing.py",
                             "replay_physical.py")]
    pins = {p.relative_to(FORMAL).as_posix(): digest(p) for p in inputs}
    start = time.time()
    data = {"complete": False, "target": target, "sources": pins, "commands": []}
    write_json(receipt, data)
    try:
        for name in names:
            file = Path("certificates") / (name + ".lean")
            obj = (BUILD / file.with_suffix(".olean")).relative_to(FORMAL)
            data["commands"].append(execute(["lean", "-j1", "-o", obj.as_posix(), file.as_posix()], env))
            write_json(receipt, data)
        cmd = execute(["lean", "-j1", audit.relative_to(FORMAL).as_posix()], env)
        printed = {n: sorted(a.split(", ")) for n, a in re.findall(
            r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", cmd["output"])}
        if set(printed) != {"ElevenTwenty." + n for n in audited} or any(set(a) - ALLOWED for a in printed.values()):
            raise RuntimeError(f"Unexpected axiom audit: {printed}")
        data.update(audited=printed, project_oleans={p.as_posix(): digest(BUILD / p.with_suffix(".olean")) for p in paths})
        data["commands"].append(cmd)
        write_json(receipt, data)
        data["commands"].append(execute(["leanchecker", "--fresh", "--verbose", target], env))
        if any(digest(FORMAL / p) != h for p, h in pins.items()) or any(
                digest(BUILD / Path(p).with_suffix(".olean")) != h for p, h in data["project_oleans"].items()):
            raise RuntimeError("Input changed during replay")
        data["complete"] = True
    except Exception as exc:
        data["error"] = str(exc)
        raise
    finally:
        data["seconds"] = time.time() - start
        write_json(receipt, data)


if __name__ == "__main__":
    main()
