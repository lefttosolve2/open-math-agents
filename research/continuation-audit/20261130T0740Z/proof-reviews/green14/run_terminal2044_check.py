"""Kernel-check two isolated modules for one conditional Green14 terminal."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

AUDITOR_SHA = "188f01ef6bb19ba659912509235b7eab0a3ccc06b0395a94acc628c520f8b4e4"
DECL = "OMA.solution"
MODULES = [
    ("control", "Green15Terminal2044Control", "guard-control.lean.txt", 300,
     "2cc2eb2583caa56dc4cc5cb3cca82ecbce06b5be280cc1f9917866422d5ecc2e",
     "82e7b89e10e89f0662179ddb21b6042762b732dc60df40ca90bb02d771eb7727"),
    ("terminal", "Green15Terminal2044", "guard.lean.txt", 1800,
     "431cf41d2a49c014d4b383deba3405da85449ea1a325657a3af89aca225928e6",
     "97573cd9d517313a04b8788662dc9b0de9b3732178ccec7911a738e056034f3f"),
]


def load_auditor(path):
    if hashlib.sha256(path.read_bytes()).hexdigest() != AUDITOR_SHA:
        raise ValueError("pinned compiler auditor hash mismatch")
    spec = importlib.util.spec_from_file_location("kernel_auditor", path)
    auditor = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(auditor)
    return auditor


def run_stage(auditor, project, dest, stage, args, timeout, record):
    log = dest / (stage + ".log")
    resources = dest / (stage + ".time")
    cmd = ["/usr/bin/time", "-v", "-o", str(resources), *auditor.FLAGS, *args]
    auditor.TIMEOUT = timeout
    start = time.monotonic()
    entry = {"stage": stage, "command": cmd, "timeout_seconds": timeout}
    record["stages"].append(entry)
    print(f"{record['module']} {stage}", flush=True)
    try:
        entry.update(auditor.execute(project, log, cmd, DECL, True))
        entry["verified"] = True
    except Exception as exc:
        entry["verified"] = False
        entry["error"] = str(exc)
        if isinstance(exc, subprocess.TimeoutExpired):
            entry["timed_out"] = True
        else:
            status = re.search(r"Lean exited (-?\d+) on", str(exc))
            if status:
                entry["exit_code"] = int(status.group(1))
        raise
    finally:
        entry.setdefault("elapsed_seconds", round(time.monotonic() - start, 3))
        if log.exists():
            entry["log"] = auditor.fingerprint(log)
            print(log.read_text(encoding="utf-8", errors="replace"), flush=True)
        if resources.exists():
            entry["resources"] = auditor.fingerprint(resources)
            print(resources.read_text(encoding="utf-8", errors="replace"), flush=True)


def check_module(auditor, inputs, project, output, spec, receipt):
    role, stem, guard_name, timeout, source_sha, guard_sha = spec
    dest = output / role
    dest.mkdir()
    source = inputs / (stem + ".lean")
    guard = inputs / guard_name
    for path, sha in [(source, source_sha), (guard, guard_sha)]:
        auditor.insist(auditor.fingerprint(path)["sha256"] == sha, f"wrong pinned bytes: {path}")
    raw = source.read_bytes()
    guard_bytes = guard.read_bytes()
    checked = raw + b"\n" + guard_bytes
    imported = f"import {stem}\n\n".encode() + guard_bytes
    record = {"role": role, "module": stem, "declaration": DECL,
              "source": auditor.fingerprint(source), "guard": auditor.fingerprint(guard),
              "augmented_source": auditor.byte_fingerprint(checked),
              "import_guard": auditor.byte_fingerprint(imported),
              "requires_evidence_for_383_closures": role == "control", "stages": [],
              "kernel_verified": False}
    receipt["modules"].append(record)
    (dest / "original.lean").write_bytes(raw)
    (dest / "guard.txt").write_bytes(guard_bytes)
    (dest / (stem + ".lean")).write_bytes(checked)
    guard_file = stem + "Guard.lean"
    (dest / guard_file).write_bytes(imported)
    obj_rel = Path(".lake/build/lib/lean") / (stem + ".olean")
    obj_dir = (project / obj_rel).parent
    obj_dir.mkdir(parents=True, exist_ok=True)
    for name in [stem + ".lean", guard_file]:
        target = project / name
        if target.exists() or target.is_symlink():
            raise ValueError(f"expected fresh project source: {target}")
    with auditor.isolate_objects(obj_dir, [stem]):
        try:
            shutil.copyfile(dest / (stem + ".lean"), project / (stem + ".lean"))
            shutil.copyfile(dest / guard_file, project / guard_file)
            run_stage(auditor, project, dest, "source", ["-o", str(obj_rel), stem + ".lean"],
                      timeout, record)
            binary = auditor.required_objects(obj_dir, stem)
            auditor.copy_objects(obj_dir, dest, binary)
            record["objects"] = binary
            run_stage(auditor, project, dest, "import-guard", [guard_file], 300, record)
            record["kernel_verified"] = True
        finally:
            (project / (stem + ".lean")).unlink(missing_ok=True)
            (project / guard_file).unlink(missing_ok=True)


def main():
    inputs, auditor_path, project, output = (Path(arg).resolve() for arg in sys.argv[1:])
    output.mkdir(parents=True, exist_ok=False)
    auditor = load_auditor(auditor_path)
    receipt = {
        "format": "green14-terminal2044-kernel-v1", "terminal_heap": 2044,
        "scope": "One Green14 finite-board terminal with ten explicit literal-color premises.",
        "color_premises": [[74, False], [77, False], [80, False], [83, False], [86, False],
                           [89, False], [92, False], [95, False], [98, True], [53, False]],
        "kernel_verified_conditional_terminal": False, "registered_full_h1_verified": False,
        "official_acceptance": False, "axiom_auditor_sha256": AUDITOR_SHA,
        "runner": auditor.fingerprint(Path(__file__).resolve()),
        "run_id": os.environ["GITHUB_RUN_ID"], "run_head": os.environ["GITHUB_SHA"],
        "formal_conjectures_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
        "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
        "reduction_blob": "3c13ae02855a990d0a05c3d0dac4b8d1aaae58c6", "modules": [],
    }
    try:
        for spec in MODULES:
            check_module(auditor, inputs, project, output, spec, receipt)
            auditor.write_json(output / "result.json", receipt)
        receipt["kernel_verified_conditional_terminal"] = True
    except Exception as exc:
        receipt["error"] = str(exc)
        raise
    finally:
        auditor.write_json(output / "result.json", receipt)
        print(json.dumps(receipt, indent=2, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
