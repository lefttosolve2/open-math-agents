"""Verify and assemble the pinned Green14 modular proof in an existing Lean project."""
import argparse
from contextlib import contextmanager
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import tempfile
import time

MANIFEST_SHA = "2ae0a6a2f1c3faff9373d653b8ef078cb6508d5aedd63913979adcfc2e462f80"
PILOT_RUN = "46360528950"
PILOT_HEAD = "cf6e3f21a82369208117061cfe3a7ad8d17f8131"
NS = "OMA.Green15H1Cert"
TARGET = "OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1"
FLAGS = ["lake", "env", "lean", "-j1", "-DElab.async=false", "-M10000"]
OBJ_PATH = Path(".lake/build/lib/lean/Green15H1")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TIMEOUT = 1800
FORMAT = "green14-kernel-batch-v1"


def insist(ok, message):
    if not ok:
        raise ValueError(message)


def unique_keys(pairs):
    result = {}
    for name, value in pairs:
        insist(name not in result, f"duplicate JSON key {name}")
        result[name] = value
    return result


def regular(path):
    insist(path.is_file() and not path.is_symlink(), f"expected a regular file: {path}")
    return path


def directory(path):
    insist(path.is_dir() and not path.is_symlink(), f"expected a directory: {path}")
    return path


def read_json(path):
    return json.loads(regular(path).read_bytes(), object_pairs_hook=unique_keys)


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def fingerprint(path):
    regular(path)
    with path.open("rb") as stream:
        sha = hashlib.file_digest(stream, "sha256").hexdigest()
    return {"bytes": path.stat().st_size, "sha256": sha}


def byte_fingerprint(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def strict_names(path, expected):
    actual = {f.name for f in directory(path).iterdir()}
    insist(actual == set(expected), f"unexpected/missing names under {path}: {actual ^ set(expected)}")


def cut_name(cut):
    return f"Cut{cut:03d}"


def cut_guard(cut):
    decl = f"{NS}.{cut_name(cut)}.verified"
    return (f"\n#check (_root_.{decl} : _root_.{NS}.Closed _root_.{NS}.cutState{cut})\n"
            f"#print axioms _root_.{decl}\n").encode()


IMPORT_GUARD = (f"import Green15H1.Main\n\n#check (_root_.OMA.solution : _root_.{TARGET})\n"
                "#print axioms _root_.OMA.solution\n").encode()


def validate_sources(project):
    manifest_file = project / "manifest.json"
    insist(fingerprint(manifest_file)["sha256"] == MANIFEST_SHA, "wrong full manifest")
    manifest = read_json(manifest_file)
    ids = manifest["all_cut_ids"]
    batches = manifest["batches"]
    insist(len(ids) == 215 and ids == sorted(set(ids)) and
           all(type(i) is int and 0 <= i < 1000 for i in ids), "invalid cut IDs")
    insist(len(batches) == 16 and all(batches) and sorted(i for b in batches for i in b) == ids,
           "batches must partition all 215 cuts exactly once")
    insist(set(manifest["cuts"]) == {str(i) for i in ids} and manifest["only_cut"] is None and
           manifest["namespace"] == NS and manifest["target"] == TARGET, "wrong manifest scope")
    stems = {"Common", "Pilot", "Main"} | {cut_name(i) for i in ids}
    insist(set(manifest["files"]) == stems and len(stems) == 218, "invalid source inventory")
    package = directory(project / "Green15H1")
    strict_names(package, [s + ".lean" for s in stems])
    for stem in sorted(stems):
        insist(fingerprint(package / (stem + ".lean")) == manifest["files"][stem],
               f"wrong source bytes: {stem}")
    return manifest


def objects(objdir, stem):
    matches = sorted(objdir.glob(f"{stem}.olean*"))
    return {f.name: fingerprint(f) for f in matches if safe_object(f.name, stem)}


def safe_object(name, stem):
    insist(re.fullmatch(re.escape(stem) + r"\.olean(?:\.[A-Za-z0-9_-]+)*", name) is not None,
           f"invalid Lean object name {name!r}")
    return True


def required_objects(objdir, stem):
    data = objects(directory(objdir), stem)
    insist(stem + ".olean" in data and all(v["bytes"] > 0 for v in data.values()),
           f"missing or empty compiled object for {stem}")
    return data


@contextmanager
def isolate_objects(objdir, stems):
    """Remove stale outputs from view. Restore the incoming workspace after the check."""
    with tempfile.TemporaryDirectory(dir=objdir.parent, prefix="green14-objects-") as temp:
        backup = Path(temp)
        original = []
        ready = False
        try:
            for stem in stems:
                for path in objdir.glob(f"{stem}.olean*"):
                    safe_object(path.name, stem)
                    regular(path).rename(backup / path.name)
                    original.append(path.name)
            ready = True
            yield
        finally:
            if ready:
                for stem in stems:
                    for path in objdir.glob(f"{stem}.olean*"):
                        safe_object(path.name, stem)
                        regular(path).unlink()
            for name in original:
                (backup / name).rename(objdir / name)


@contextmanager
def with_guard(source, original, checked):
    try:
        source.write_bytes(checked)
        yield
    finally:
        source.write_bytes(original)


def utc():
    return datetime.now(timezone.utc).isoformat(timespec="milliseconds")


def audit_log(path, decl, type_guard):
    body = regular(path).read_text(encoding="utf-8", errors="strict")
    insist(not re.search(r"(?im)\berror:|\bsorryAx\b|\buses ['`]sorry['`]", body),
           f"error or admission in {path}")
    if type_guard:
        insist(re.search(r"(?m)^" + re.escape(decl) + r"\s*:", body),
               f"no root-qualified type guard output for {decl}")
    reports = re.findall(r"(?m)^'" + re.escape(decl) +
                         r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$", body)
    insist(len(reports) == 1, f"expected one axiom report for {decl} in {path}")
    names = [v.strip() for v in reports[0].split(",") if v.strip()]
    insist(len(names) == len(set(names)) and set(names) <= ALLOWED, f"unexpected axioms for {decl}: {names}")
    return sorted(names)


def execute(project, log, command, decl, type_guard):
    start = utc()
    clock = time.monotonic()
    print(f"{start} compiling {decl}", flush=True)
    with log.open("xb") as out:
        proc = subprocess.Popen(command, cwd=project, stdout=out, stderr=subprocess.STDOUT,
                                start_new_session=True)
        try:
            status = proc.wait(timeout=TIMEOUT)
        except BaseException:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            proc.wait()
            raise
    finished = utc()
    elapsed = round(time.monotonic() - clock, 3)
    print(f"{finished} {decl} exit={status} wall={elapsed:.3f}s", flush=True)
    insist(status == 0, f"Lean exited {status} on {decl}: {log}")
    return {"command": command, "started_utc": start, "finished_utc": finished,
            "elapsed_seconds": elapsed, "exit_code": status, "timeout_seconds": TIMEOUT,
            "axioms": audit_log(log, decl, type_guard), "log": fingerprint(log)}


def command_for(stem):
    return FLAGS + ["-o", (OBJ_PATH / (stem + ".olean")).as_posix(), f"Green15H1/{stem}.lean"]


def copy_objects(src, dst, data):
    for name, expected in data.items():
        origin = regular(src / name)
        target = dst / name
        insist(not target.exists() and not target.is_symlink(), f"output file already exists: {target}")
        shutil.copyfile(origin, target)
        insist(fingerprint(target) == expected, f"object copy mismatch: {target}")


def run_batch(options, project, manifest, objdir, out, provenance, common):
    batch = options.batch
    insist(0 <= batch < 16, "batch must be in the range 0..15")
    entries = []
    for cut in manifest["batches"][batch]:
        stem = cut_name(cut)
        source = project / "Green15H1" / (stem + ".lean")
        original = regular(source).read_bytes()
        augmented = original + cut_guard(cut)
        decl = f"{NS}.{stem}.verified"
        with isolate_objects(objdir, [stem]), with_guard(source, original, augmented):
            verification = execute(project, out / "logs" / (stem + ".log"), command_for(stem), decl, True)
            binary = required_objects(objdir, stem)
            copy_objects(objdir, out / "objects", binary)
        insist(fingerprint(source) == manifest["files"][stem], f"source restoration failed: {stem}")
        entries.append({"cut": cut, "source": manifest["files"][stem], "guarded_source": byte_fingerprint(augmented),
                        "verification": verification, "objects": binary})
    insist(required_objects(objdir, "Common") == common, "Common changed during batch")
    receipt = {"schema": FORMAT, "batch": batch, "provenance": provenance, "common_objects": common,
               "cut_ids": manifest["batches"][batch], "entries": entries}
    write_json(out / "receipt.json", receipt)


def check_receipt(project, manifest, batch, root, provenance, common):
    directory(root)
    strict_names(root, ["receipt.json", "objects", "logs"])
    directory(root / "objects")
    directory(root / "logs")
    receipt = read_json(root / "receipt.json")
    insist(set(receipt) == {"schema", "batch", "provenance", "common_objects", "cut_ids", "entries"},
           f"bad receipt schema in batch {batch}")
    ids = manifest["batches"][batch]
    insist(receipt["schema"] == FORMAT and type(receipt["batch"]) is int and receipt["batch"] == batch and
           receipt["provenance"] == provenance and receipt["common_objects"] == common and
           receipt["cut_ids"] == ids and [e["cut"] for e in receipt["entries"]] == ids,
           f"batch {batch} provenance or coverage mismatch")
    all_objects = {}
    expected_logs = []
    for cut, item in zip(ids, receipt["entries"], strict=True):
        stem = cut_name(cut)
        decl = f"{NS}.{stem}.verified"
        insist(set(item) == {"cut", "source", "guarded_source", "verification", "objects"} and
               type(item["cut"]) is int, f"bad cut schema: {stem}")
        src = regular(project / "Green15H1" / (stem + ".lean")).read_bytes()
        insist(item["source"] == manifest["files"][stem] and
               item["guarded_source"] == byte_fingerprint(src + cut_guard(cut)), f"wrong source pair: {stem}")
        verified = item["verification"]
        insist(set(verified) == {"command", "started_utc", "finished_utc", "elapsed_seconds", "exit_code",
                                 "timeout_seconds", "axioms", "log"}, f"bad verification schema: {stem}")
        elapsed = verified["elapsed_seconds"]
        insist(type(elapsed) in (float, int) and 0 <= elapsed < float("inf") and
               datetime.fromisoformat(verified["finished_utc"]) >= datetime.fromisoformat(verified["started_utc"])
               and type(verified["exit_code"]) is int and verified["exit_code"] == 0 and
               verified["command"] == command_for(stem) and verified["timeout_seconds"] == TIMEOUT,
               f"invalid verification record: {stem}")
        name = stem + ".log"
        expected_logs.append(name)
        log = root / "logs" / name
        insist(fingerprint(log) == verified["log"] and audit_log(log, decl, True) == verified["axioms"],
               f"invalid supporting log: {stem}")
        data = item["objects"]
        insist(type(data) is dict and stem + ".olean" in data, f"missing compiled object: {stem}")
        for name, expected in data.items():
            safe_object(name, stem)
            got = fingerprint(root / "objects" / name)
            insist(got == expected and got["bytes"] > 0, f"wrong compiled object: {name}")
        all_objects.update(data)
    strict_names(root / "objects", all_objects)
    strict_names(root / "logs", expected_logs)
    return all_objects


def assemble(options, project, manifest, objdir, out, provenance, common):
    receipts = directory(options.receipts.resolve())
    strict_names(receipts, [f"batch-{i:02d}" for i in range(16)])
    batches = []
    for i in range(16):
        root = receipts / f"batch-{i:02d}"
        batches.append(check_receipt(project, manifest, i, root, provenance, common))
    stems = [cut_name(i) for i in manifest["all_cut_ids"]]
    with isolate_objects(objdir, stems + ["Main"]):
        for i, data in enumerate(batches):
            copy_objects(receipts / f"batch-{i:02d}" / "objects", objdir, data)
        main_log = out / "logs" / "Main.log"
        main = execute(project, main_log, command_for("Main"), "OMA.solution", False)
        main_objects = required_objects(objdir, "Main")
        guard = out / "Green15VerifiedGuard.lean"
        guard.write_bytes(IMPORT_GUARD)
        with tempfile.TemporaryDirectory(dir=project, prefix="green14-import-") as tmp:
            guard_source = Path(tmp) / guard.name
            shutil.copyfile(guard, guard_source)
            check = execute(project, out / "logs" / "ImportGuard.log",
                            FLAGS + [str(guard_source.relative_to(project))], "OMA.solution", True)
        copy_objects(objdir, out / "objects", main_objects)
    insist(required_objects(objdir, "Common") == common, "Common changed during assembly")
    write_json(out / "result.json", {"schema": "green14-modular-assembly-v1", "provenance": provenance,
               "common_objects": common, "receipt_sha256": [
                   fingerprint(receipts / f"batch-{i:02d}" / "receipt.json")["sha256"] for i in range(16)],
               "verified_cut_ids": manifest["all_cut_ids"], "main_source": manifest["files"]["Main"],
               "main_objects": main_objects, "main_check": main, "import_guard": check,
               "guard_source": fingerprint(guard), "declaration": "OMA.solution", "target": TARGET,
               "kernel_verified_H1": True, "official_acceptance": False})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    for name in ("batch", "assemble"):
        p = sub.add_parser(name)
        p.add_argument("--project", required=True, type=Path)
        p.add_argument("--output", required=True, type=Path)
        p.add_argument("--run-head", required=True)
        p.add_argument("--run-id", default=os.environ.get("GITHUB_RUN_ID"))
        p.add_argument("--pilot-run", required=True)
        p.add_argument("--pilot-head", required=True)
        if name == "batch":
            p.add_argument("--batch", required=True, type=int)
        else:
            p.add_argument("--receipts", required=True, type=Path)
    options = parser.parse_args()
    insist(options.pilot_run == PILOT_RUN and options.pilot_head == PILOT_HEAD, "wrong pilot run or head")
    insist(re.fullmatch(r"[0-9a-f]{40}", options.run_head), "invalid run head")
    if "GITHUB_SHA" in os.environ:
        insist(os.environ["GITHUB_SHA"] == options.run_head, "run head differs from GITHUB_SHA")
    if "GITHUB_RUN_ID" in os.environ:
        insist(options.run_id == os.environ["GITHUB_RUN_ID"], "run ID differs from GITHUB_RUN_ID")
    if options.run_id is not None:
        insist(re.fullmatch(r"[0-9]+", options.run_id), "invalid run ID")
    project = directory(options.project.resolve())
    manifest = validate_sources(project)
    objdir = directory(project / OBJ_PATH)
    common = required_objects(objdir, "Common")
    insist(not options.output.is_symlink(), "output directory must not be a symlink")
    out = options.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    strict_names(out, [])
    (out / "logs").mkdir()
    (out / "objects").mkdir()
    provenance = {"manifest_sha256": MANIFEST_SHA, "run_head": options.run_head, "run_id": options.run_id,
                  "pilot_run": PILOT_RUN, "pilot_head": PILOT_HEAD, "namespace": NS, "target": TARGET,
                  "runner_sha256": fingerprint(Path(__file__).resolve())["sha256"]}
    if options.action == "batch":
        run_batch(options, project, manifest, objdir, out, provenance, common)
    else:
        assemble(options, project, manifest, objdir, out, provenance, common)


if __name__ == "__main__":
    main()
