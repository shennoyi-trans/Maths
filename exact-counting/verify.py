"""Audit byte digests and optionally reproduce the exact-counting records."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import re
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
EXTERNAL = "sources/openai_quantitative_contraction.tex"
PIN = "10914f7bc5895eb94048adecded34229865b63e7fe4914abd4d5482c59e6d952"
UPSTREAM = ("https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/"
            "preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/"
            "build/quantitative-contraction.tex")
HELPERS = {
    "joint_scalar": "9beb6274c70984d21cda45cf475b8f44cde2a418a897ef2942b5277fa629c091",
    "signed_chains": "749deb50911c2a2a30af51c6fae2b85f76b4052d97be17a53649e08ffc078425",
    "square_feedback": "7b6e6fc95489c71ebb7747d8bfdaa7fbdf43fa81942ae3afa7738abda5a3c889",
}


def check(test, message):
    if not test:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def snapshot():
    files = {}
    for line in (ROOT / "SHA256SUMS").read_text("ascii").splitlines():
        expected, name = line.split("  ", 1)
        path = (ROOT / name).resolve()
        check(ROOT in path.parents and name not in files, name)
        data = path.read_bytes()
        check(digest(data) == expected, f"Changed file {name}")
        files[name] = data
    for folder, ext, count in [("paper", "md", 38), ("experiments", "py", 50),
                               ("results", "json", 48)]:
        names = {p.relative_to(ROOT).as_posix() for p in (ROOT / folder).glob(f"*.{ext}")}
        check(len(names) == count and names <= files.keys(), f"Incomplete {folder}")
    for stem, sha in HELPERS.items():
        name = f"experiments/{stem}.py"
        data = (ROOT.parent / "joint-contraction" / name).read_bytes()
        check(name not in files and digest(data) == sha, f"Wrong helper {stem}")
        files[name] = data
    # Restore the historical relative links solely in the replay image.
    for name in files:
        if name.startswith("paper/") and not name.startswith("paper/half-turn"):
            # Restore TeX delimiters used in the original digests. Display
            # delimiters each occupy a line. Inline formulas may span lines.
            data = re.sub(rb"\$\$(.*?)\$\$", lambda m: b"\\[" + m[1] + b"\\]",
                          files[name], flags=re.S)
            data = re.sub(rb"\$(.*?)\$", lambda m: b"\\(" + m[1] + b"\\)", data, flags=re.S)
            files[name] = data.replace(b"](../../joint-contraction/paper/", b"](").replace(
                b"](" + UPSTREAM.encode() + b")", b"](../" + EXTERNAL.encode() + b")")
    return files


def bound_files(files):
    runs = {}
    for name, data in files.items():
        if not name.startswith("results/"):
            continue
        rec = json.loads(data)
        stem = Path(name).stem
        script = f"experiments/{stem}.py"
        refs = {}
        for key in ("sources", "hashes", "sha256", "script", "reference_sha256"):
            if key not in rec:
                continue
            values = rec[key]
            if isinstance(values, str):
                values = {"results/dense_caps.json" if key == "reference_sha256" else script: values}
            for ref, sha in values.items():
                ref = ref.replace("\\", "/")
                if "/" not in ref:
                    folder = {".md": "paper", ".json": "results", ".py": "experiments"}
                    ref = folder[Path(ref).suffix] + "/" + ref
                actual = PIN if ref == EXTERNAL else digest(files[ref])
                check(sha == actual, f"Bad source binding in {name} for {ref}")
                refs[ref] = sha
        check(script in refs and name not in refs, f"Missing or circular binding {name}")
        runs[stem] = refs
    check(len(runs) == 48, "Expected 48 experiment records")
    return runs


def parsed(data):
    obj = json.loads(data)
    if "hashes" in obj:
        obj["hashes"] = {k.replace("\\", "/"): v for k, v in obj["hashes"].items()}
    return json.dumps(obj, sort_keys=True, allow_nan=False)


def replay(stem, refs, files):
    target = f"results/{stem}.json"
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "results").mkdir()
        for name, data in files.items():
            # two_track_dense reads the kernel record at import time, even through
            # several layers of indirect imports. Never give a job its own output.
            kernel_input = name == "results/kernel_two_cycles.json" and name != target
            if not kernel_input and name not in refs and not name.startswith(("experiments/", "paper/")):
                continue
            path = work / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        check(not (work / target).exists(), "Output already present")
        subprocess.run([sys.executable, "-B", "-X", "utf8", f"experiments/{stem}.py"],
                       cwd=work, check=True, stdout=subprocess.DEVNULL)
        check(parsed((work / target).read_bytes()) == parsed(files[target]), f"Mismatch {stem}")
    print(f"OK {stem}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--run", nargs="+", metavar="STEM")
    group.add_argument("--all", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--source", type=Path, help="pinned quantitative-contraction.tex")
    args = parser.parse_args()
    files = snapshot()
    runs = bound_files(files)
    if args.source:
        data = args.source.read_bytes()
        if digest(data) != PIN:
            data += b"\n"
        check(digest(data) == PIN, "Wrong external source")
        files[EXTERNAL] = data
    print(f"Manifest OK. Verified {sum(map(len, runs.values()))} file bindings in "
          f"{len(runs)} records.", flush=True)
    names = args.run or []
    if args.all:
        names = sorted(runs, key=lambda s: s not in ("protected_turns", "kernel_digits"))
    if args.jobs < 1 or set(names) - runs.keys():
        parser.error("Use positive --jobs and known experiment stems.")
    if not args.source and any(EXTERNAL in runs[s] for s in names):
        parser.error("paired_transport needs --source. See SOURCES.md.")
    if names:
        with ThreadPoolExecutor(args.jobs) as pool:
            list(pool.map(lambda s: replay(s, runs[s], files), names))
        print(f"Matched {len(names)} regenerated outputs.")


if __name__ == "__main__":
    main()
