"""Check the frozen proof bundle and optionally rerun the five paper experiments."""

import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


PROOF = Path(__file__).resolve().parent / "proof"
EXPERIMENTS = (
    "source_row_read",
    "packetwise_child_read",
    "ordered_crossing",
    "active_far_pool_count",
    "joint_rank_audit",
)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_manifest():
    lines = (PROOF / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    entries = [line.split("  ", 1) for line in lines]
    if len(entries) != 345 or len({name for _, name in entries}) != 345:
        raise SystemExit("Expected 345 unique manifest entries")
    for expected, name in entries:
        path = (PROOF / name).resolve()
        if PROOF not in path.parents or not path.is_file() or digest(path) != expected:
            raise SystemExit(f"Missing file or SHA-256 mismatch: {name}")
    print(f"Verified {len(entries)} proof files.", flush=True)


def run_examples():
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        for name in ("experiments", "formal/certificates"):
            shutil.copytree(PROOF / name, work / name, ignore=shutil.ignore_patterns(
                "__pycache__", ".lake", "*.olean", "*.ilean"))
        (work / "results").mkdir()
        for name in EXPERIMENTS:
            subprocess.run([sys.executable, "-B", f"experiments/{name}.py"],
                           cwd=work, check=True)
            result = Path("results") / f"{name}.json"
            actual = json.loads((work / result).read_bytes())
            expected = json.loads((PROOF / result).read_bytes())
            if name == "joint_rank_audit":
                # Check each prior-file hash against its own platform's line endings.
                prior = "results/active_far_pool_count.json"
                for base, data in ((work, actual), (PROOF, expected)):
                    if data.pop("prior_certificate_sha256") != digest(base / prior):
                        raise SystemExit(f"Invalid certificate link in {result}")
            if actual != expected:
                raise SystemExit(f"Experiment differs from the archived result: {name}")
        print("All five experiments match the archived results.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experiments", action="store_true",
                        help="run the finite examples in a temporary directory")
    args = parser.parse_args()
    check_manifest()
    if args.experiments:
        run_examples()
