#!/usr/bin/env python3
"""Observe the official checker's Lake calls without changing arguments/output/status."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from datetime import datetime, timezone


def main():
    args = sys.argv[1:]
    if len(args) == 2 and args[0] == "build":
        phase = "build"
    elif len(args) == 3 and args[:2] == ["env", "lean"]:
        phase = "proof"
    else:
        raise SystemExit("Unexpected official checker invocation; refusing to guess")
    out = Path(os.environ["FLEET_EVIDENCE"])
    record = {
        "argv": [os.environ["FLEET_REAL_LAKE"], *args],
        "cwd": os.getcwd(),
        "started_at": datetime.now(timezone.utc).isoformat(),
        "lean_num_threads": os.environ.get("LEAN_NUM_THREADS"),
        "exit_code": None,
    }
    if phase == "proof":
        submitted = Path(args[2]).read_bytes()
        (out / "compiled-submission.lean").write_bytes(submitted)
        record["compiled_sha256"] = hashlib.sha256(submitted).hexdigest()
    meta = out / (phase + "-invocation.json")
    meta.write_text(json.dumps(record, indent=2) + "\n")
    with (out / (phase + ".log")).open("wb") as log:
        child = subprocess.Popen(record["argv"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        while chunk := child.stdout.read1(65536):
            log.write(chunk)
            log.flush()
            sys.stdout.buffer.write(chunk)
            sys.stdout.buffer.flush()
        code = child.wait()
    record.update(exit_code=code, finished_at=datetime.now(timezone.utc).isoformat())
    meta.write_text(json.dumps(record, indent=2) + "\n")
    return code if code >= 0 else 128 - code


if __name__ == "__main__":
    sys.exit(main())
