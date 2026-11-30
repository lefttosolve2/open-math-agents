"""Replay the byte-preserved independent review in a temporary input layout.

Requires Python 3 and SymPy. No network access or Lean installation is used.
"""
import argparse
import hashlib
import importlib.metadata
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
PACKETS = {
    "Erdos827": {
        "folder": "erdos827",
        "original": "erdos-work",
        "files": ["SHARED_EDGE_COUNTING_GAP.md", "check_shared_edge_multiplicity.py",
                  "SHARED_EDGE_MULTIPLICITY_AUDIT.json", "certify_gp_extension.py",
                  "GP_EXTENSION_POLYNOMIALS.json"],
    },
    "A086811": {
        "folder": "a086811",
        "original": "green-work/a086811-total",
        "files": ["TOTAL_SERIES_CONVOLUTION_OBSTRUCTION.md", "total_obstruction.py",
                  "EXACT_CERTIFICATE.json"],
    },
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--temp-dir", type=Path,
                        help="Parent for the temporary replay directory; defaults to Python's normal temporary directory selection")
    parser.add_argument("--output", type=Path,
                        help="Optionally save a concise replay receipt; the original evidence is never rewritten")
    args = parser.parse_args()
    expected_path = HERE / "INDEPENDENT_REVIEW.json"
    expected = json.loads(expected_path.read_text())
    reviewer = HERE / "independent_review.py"
    reviewer_sha = sha256(reviewer)
    copied_files = 0

    with tempfile.TemporaryDirectory(prefix="oma-math-review-", dir=args.temp_dir) as directory:
        temporary = Path(directory).resolve()
        for section, packet in PACKETS.items():
            source = HERE.parent / packet["folder"]
            receipt = json.loads((source / "INDEPENDENT_MATH_REVIEW.json").read_text())
            require(receipt["independent_review_script_sha256"] == reviewer_sha,
                    "The preserved independent reviewer differs from the reviewed script")
            require(receipt["review"] == expected[section],
                    "The individual and combined review receipts disagree: " + section)
            require(receipt["lean_checked"] is False and receipt["new_catalog_closure"] is False,
                    "Unexpected claim of Lean acceptance or a new catalog closure")
            if section == "Erdos827":
                require(receipt["symbolic_gp_review"] == expected["GP_symbolic_certificate"],
                        "The symbolic GP review receipts disagree")
            records = {record["path"]: record for record in expected[section]["inputs"]}
            required_paths = {packet["original"] + "/" + name for name in packet["files"]}
            require(set(records) == required_paths, "Unexpected input set: " + section)
            destination = temporary / packet["original"]
            destination.mkdir(parents=True)
            for name in packet["files"]:
                origin = source / name
                record = records[packet["original"] + "/" + name]
                require(origin.stat().st_size == record["bytes"] and sha256(origin) == record["sha256"],
                        "Input does not match its frozen review hash: " + str(origin))
                shutil.copyfile(origin, destination / name)
                copied_files += 1

        review_directory = temporary / "math_artifact_review"
        review_directory.mkdir()
        runnable = review_directory / "independent_review.py"
        shutil.copyfile(reviewer, runnable)
        require(sha256(runnable) == reviewer_sha, "The copied reviewer bytes changed")
        environment = os.environ.copy()
        environment.pop("PYTHONOPTIMIZE", None)  # The preserved verifier uses assertions.
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        completed = subprocess.run([sys.executable, "-B", str(runnable)], cwd=temporary,
                                   env=environment, text=True, capture_output=True)
        if completed.returncode:
            sys.stderr.write(completed.stdout + completed.stderr)
            raise RuntimeError("Independent verification failed")
        actual = json.loads((review_directory / "INDEPENDENT_REVIEW.json").read_text())
        require(actual == expected,
                "The fresh mathematical conclusions or input hashes differ from the recorded review")

    receipt = {
        "result": "PASS",
        "method": "Byte-preserved reviewer executed against temporary copies in its original relative directory layout",
        "comparison": "Complete decoded review payloads agree, including all conclusions, exact arithmetic values, scope checks, and input hashes",
        "reviewed_input_files": copied_files,
        "independent_review_script_sha256": reviewer_sha,
        "recorded_combined_review_sha256": sha256(expected_path),
        "runtime": {"python": sys.version.split()[0], "sympy": importlib.metadata.version("sympy")},
        "verdicts": {section: expected[section]["verdict"] for section in PACKETS},
        "symbolic_gp_verdict": expected["GP_symbolic_certificate"]["verdict"],
        "original_evidence_modified": False,
        "lean_checked": False,
    }
    encoded = json.dumps(receipt, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded)
    print(encoded, end="")


if __name__ == "__main__":
    main()
