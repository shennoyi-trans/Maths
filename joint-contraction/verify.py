"""Verify research files, then optionally replay experiments outside the checkout."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
CAT = "formal/certificates/RepairedCatalogue.lean"
EXTERNAL = "sources/openai_quantitative_contraction.tex"
SOURCE_HASH = "10914f7bc5895eb94048adecded34229865b63e7fe4914abd4d5482c59e6d952"
UPSTREAM = ("https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/"
            "preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/"
            "build/quantitative-contraction.tex")
CORE = "ternary_ring joint_digits signed_chains square_feedback".split()
CPP = {"joint_paths": ("joint_paths.jsonl", ["12", "13"]),
       "pair_search": ("pair_search.txt", [])}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(test, message):
    if not test:
        raise ValueError(message)


def load_snapshot():
    lines = (ROOT / "SHA256SUMS").read_text("ascii").splitlines()
    snapshot = {}
    for line in lines:
        expected, name = line.split("  ", 1)
        path = (ROOT / name).resolve()
        require(ROOT in path.parents and name not in snapshot, name)
        data = path.read_bytes()
        require(digest(data) == expected, f"Snapshot mismatch in {name}")
        snapshot[name] = data
    require(len(snapshot) == 244, "Incomplete manifest")
    snapshot[CAT] = (ROOT.parent / "newton-width/proof" / CAT).read_bytes()
    # Historic certificates used a local relative link. Reconstruct the original
    # Markdown bytes for their hashes, leaving the public GitHub links intact.
    for name in snapshot:
        if name.startswith("paper/"):
            snapshot[name] = snapshot[name].replace(
                b"](" + UPSTREAM.encode() + b")", b"](../" + EXTERNAL.encode() + b")")
    return snapshot


def parse_records(snapshot):
    runs = {}
    for name, data in snapshot.items():
        if not name.startswith("results/") or not name.endswith(".json"):
            continue
        rec = json.loads(data)
        script = Path(name).stem.removesuffix("_strip")
        script_path = f"experiments/{script}.py"
        refs = {}
        for key in ("hashes", "source", "sources", "sha256", "source_sha256"):
            if key not in rec:
                continue
            values = rec[key]
            if isinstance(values, str):
                values = {script_path: values}
            for raw, sha in values.items():
                ref = raw.replace("\\", "/")
                if "/" not in ref:
                    ref = "experiments/" + ref + ("" if "." in ref else ".py")
                expected = SOURCE_HASH if ref == EXTERNAL else digest(snapshot[ref])
                require(sha == expected, f"Invalid source hash in {name} for {raw}")
                refs[ref] = sha
        require(script_path in refs and script not in runs, f"Unbound script for {name}")
        runs[script] = (name, EXTERNAL in refs)
    require(len(runs) == 77, "Expected 77 Python records")
    return runs


def replay_python(work, script, name, snapshot):
    # Every script writes its own output. Give each a private results directory
    # with only the frozen inputs it may read, never the expected output.
    for ref, data in snapshot.items():
        if ref == name or ref.startswith("history/"):
            continue
        if ref.startswith("results/") and ref not in {
            "results/multiscale_filter.json", "results/split_pairs.json",
            "results/twist_blocks.json", "results/ring_free.json", "results/joint_paths.jsonl"
        }:
            continue
        path = work / ref
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    subprocess.run([sys.executable, "-B", "-X", "utf8", f"experiments/{script}.py"],
                   cwd=work, check=True, stdout=subprocess.DEVNULL)
    got = json.loads((work / name).read_bytes())
    expected = json.loads(snapshot[name])
    if script == "ring_free_paths":
        for record in (got, expected):
            record["hashes"] = {k.replace("\\", "/"): v for k, v in record["hashes"].items()}
    require(got == expected, f"Result mismatch in {name}")


def replay_cpp(work, script, snapshot):
    output, args = CPP[script]
    exe = work / f"{script}.exe"
    source = work / f"{script}.cpp"
    source.write_bytes(snapshot[f"experiments/{script}.cpp"])
    subprocess.run(["g++", "-std=c++17", "-O3", str(source), "-o", str(exe)],
                   cwd=work, check=True)
    got = subprocess.check_output([str(exe), *args], cwd=work)
    require(got.splitlines() == snapshot["results/" + output].splitlines(),
            f"Search differs from {output}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--experiments", action="store_true", help="run four core Python checks")
    group.add_argument("--run", nargs="+", metavar="NAME", help="run selected experiment stems")
    group.add_argument("--all", action="store_true", help="run all 77 Python checks and both searches")
    parser.add_argument("--source", type=Path, help="path to the pinned quantitative-contraction.tex")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    snapshot = load_snapshot()
    runs = parse_records(snapshot)
    print("Verified 244 archived files and source references in 77 Python records.", flush=True)
    selected = (sorted(runs) + list(CPP) if args.all else
                CORE if args.experiments else args.run or [])
    if args.jobs < 1 or set(selected) - runs.keys() - CPP.keys():
        parser.error("Use positive --jobs and valid script names without extensions.")
    if args.source:
        data = args.source.read_bytes()
        if digest(data) != SOURCE_HASH:
            data += b"\n"
        require(digest(data) == SOURCE_HASH, "Wrong external source revision or line endings")
        snapshot[EXTERNAL] = data
    elif any(runs[s][1] for s in selected if s in runs):
        parser.error("This selection needs --source (see README.md).")

    def run(script):
        with tempfile.TemporaryDirectory() as tmp:
            if script in CPP:
                replay_cpp(Path(tmp), script, snapshot)
            else:
                replay_python(Path(tmp), script, runs[script][0], snapshot)
        print(f"OK {script}", flush=True)

    if selected:
        with ThreadPoolExecutor(args.jobs) as pool:
            list(pool.map(run, selected))
        print(f"Matched {len(selected)} archived experiment outputs.")


if __name__ == "__main__":
    main()
