"""Replay the repaired layout's scheduled crossing. Compilation can resume."""
import json
import os
from pathlib import Path
import re
import subprocess

from replay_physical import FORMAL, RESULTS, digest


MODULES = (
    "PascalInverse", "PhysicalModeMap", "FullFrameTransfer", "AllMaskRank",
    "OrderedModeMap", "PrefixConnectivity", "OrderedSyndrome", "AllOrderCrossing",
    "AdmissibleRoot", "SelectedCrossing", "ScheduledCrossing",
)
TARGET = "certificates.ScheduledCrossing"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BIN = FORMAL/"toolchains/lean-4.35.0-windows/bin"
BUILD = FORMAL/".lake/build/lib/lean"
CACHE = FORMAL/".lake/scheduled-crossing-replay"


def closure(root):
    files = set()
    pending = [root]
    while pending:
        name = pending.pop()
        path = Path(*name.split(".")).with_suffix(".lean")
        if path in files:
            continue
        files.add(path)
        source = (FORMAL/path).read_text(encoding="utf8")
        for line in re.findall(r"^(?:(?:public|meta|all)\s+)*import[ \t]+([^\n]+)", source, re.M):
            for module in line.partition("--")[0].split():
                if module.partition(".")[0] in {"certificates", "ElevenTwenty"}:
                    pending.append(module)
    return files


def write_json(path, data):
    temp = path.with_suffix(".pending")
    temp.write_text(json.dumps(data, indent=2), encoding="utf8")
    temp.replace(path)


def execute(args, env):
    print(" ".join(args), flush=True)
    proc = subprocess.run([str(BIN/"lake.exe"), "env", *args], cwd=FORMAL, env=env,
                          capture_output=True, encoding="utf8", errors="strict")
    out = proc.stdout + proc.stderr
    if proc.returncode or re.search(r"warning:|error:|error\(|uncaught exception|sorryAx", out):
        raise RuntimeError(out[-9000:])
    return {"args": args, "exit_code": proc.returncode, "output": out}


def main():
    CACHE.mkdir(parents=True, exist_ok=True)
    receipt = RESULTS/"scheduled_crossing_kernel_receipt.json"
    write_json(receipt, {"complete": False})
    sources = closure(TARGET)
    extra = [Path(x) for x in ("lean-toolchain", "lake-manifest.json", "lakefile.toml",
                               "replay_scheduled_crossing.py", "replay_physical.py")]
    pins = {p.as_posix(): digest(FORMAL/p) for p in sorted(sources.union(extra))}
    tools = {n: digest(BIN/n) for n in ("lake.exe", "lean.exe", "leanchecker.exe")}
    commands = []
    audited = {}
    env = {**os.environ, "PATH":str(BIN)+os.pathsep+os.environ["PATH"], "LEAN_ABORT_ON_PANIC":"1"}
    for name in MODULES:
        source = Path("certificates", name+".lean")
        if source not in sources:
            raise RuntimeError(f"{name} absent from target import closure")
        olean = BUILD/source.with_suffix(".olean")
        inputs = sorted(closure("certificates."+name)-{source})
        deps = {p.as_posix(): digest(BUILD/p.with_suffix(".olean")) for p in inputs}
        args = ["lean", "-j1", "-o", olean.relative_to(FORMAL).as_posix(), source.as_posix()]
        key = {"sources":pins, "tools":tools, "imports":deps, "args":args}
        path = CACHE/(name+".json")
        previous = json.loads(path.read_text(encoding="utf8")) if path.exists() else {}
        if previous.get("key")==key and olean.exists() and previous["olean"]==digest(olean):
            command = previous["command"]
            print(f"Resuming after verified compilation of {name}", flush=True)
        else:
            command = execute(args, env)
            write_json(path, {"key":key, "command":command, "olean":digest(olean)})
        commands.append(command)
        expected = set(re.findall(r"^#print axioms (\S+)", (FORMAL/source).read_text(encoding="utf8"), re.M))
        printed = {decl:sorted(ax.strip() for ax in group.split(",") if ax.strip()) for decl,group
                   in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", command["output"])}
        if set(printed)!=expected or any(set(ax)-ALLOWED for ax in printed.values()):
            raise RuntimeError(f"Unexpected axiom audit for {name}: {printed}")
        audited.update(printed)
    images = {p.as_posix():digest(BUILD/p.with_suffix(".olean")) for p in sorted(sources)}
    commands.append(execute(["leanchecker", "--fresh", "--verbose", TARGET], env))
    if any(digest(FORMAL/p)!=d for p,d in pins.items()) or any(
            digest(BUILD/Path(p).with_suffix(".olean"))!=d for p,d in images.items()):
        raise RuntimeError("Sources or project imports changed during replay")
    if "ElevenTwenty.ScheduledCrossing.installed" not in audited:
        raise RuntimeError("Missing scheduled theorem")
    write_json(receipt, {"complete":True, "sources":pins, "project_oleans":images, "tools":tools,
                         "commands":commands, "audited":audited, "main_theorem_verified":False})
    print(f"Fresh scheduled crossing replay passed for {len(audited)} printed declarations.", flush=True)


if __name__ == "__main__":
    main()
