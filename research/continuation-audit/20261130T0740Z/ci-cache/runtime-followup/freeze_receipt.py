#!/usr/bin/env python3
"""Freeze a status-only follow-up from preserved GitHub API and job-log evidence."""
import hashlib, json
from pathlib import Path
root = Path(__file__).resolve().parent
jobs = json.loads((root / "jobs_api_snapshot.json").read_text())
run = json.loads((root / "run_api_snapshot.json").read_text())
shards = [j for j in jobs["jobs"] if j["name"].startswith("check (")]
counts = {}
for j in shards:
    key = j.get("conclusion") or j["status"]
    counts[key] = counts.get(key, 0) + 1
assert len(shards) == 64, len(shards)
assert not any(j.get("conclusion") not in (None, "success", "skipped") for j in jobs["jobs"])
completed = [j for j in shards if j.get("conclusion") == "success"]
restore = [j["id"] for j in shards if any("actions/cache/restore" in s["name"] and s.get("conclusion") == "success" for s in j["steps"])]
started = [j["id"] for j in shards if any(s["name"] == "Start the worker" and s.get("conclusion") == "success" for s in j["steps"])]
assert len(completed) == 30
assert len(restore) >= len(completed) and len(started) >= len(completed)
j0 = next(j for j in jobs["jobs"] if j["id"] == 141699582335)
assert j0["conclusion"] == "success"
log = (root / "completed_shard_0_job_141699582335.log").read_text()
assert "08:14:57 #80 c8e1b5557c: accepted kernel accepted; axioms within propext, Classical.choice, Quot.sound" in log
assert "08:21:08 published 1 verdicts" in log
assert "Final size is 730 bytes. Artifact ID is 15358268007" in log
paths = ["jobs_api_snapshot.json", "jobs_runtime_projection.json", "run_api_snapshot.json", "completed_shard_0_job_141699582335.log"]
receipt = {
    "schema_version": 1,
    "status": "PASS_FOR_OBSERVED_CACHE_AND_WORKER_RUNTIME_SCOPE",
    "frozen_at": "2026-11-30 08:43:24 UTC",
    "repository": "tharunekam/open-math-agents",
    "run_id": 46374073397,
    "run_url": "https://github.com/tharunekam/open-math-agents/actions/runs/46374073397",
    "repair_merge_commit": "30af27d267d86e8f182232a920600d266c9f4037",
    "snapshot_note": "The saved run and job APIs were fetched separately during the audit. The run-level payload still said queued; job-level payload is the evidence for actual execution. frozen_at is the receipt freeze time, not an invented exact API fetch time.",
    "total_jobs": jobs["total_count"],
    "shard_jobs": len(shards),
    "shard_conclusions_or_statuses": counts,
    "other_jobs": [{k:j.get(k) for k in ("id","name","status","conclusion","started_at","completed_at")} for j in jobs["jobs"] if j not in shards],
    "successful_strict_restore_job_ids": restore,
    "successful_start_worker_job_ids": started,
    "completed_shard_job_ids": [j["id"] for j in completed],
    "failed_or_cancelled_jobs_observed": [],
    "completed_shard_log_evidence": {
        "job_id": j0["id"], "name": j0["name"], "completed_at": j0["completed_at"],
        "observed_accepted_pr": 80, "observed_head_prefix": "c8e1b5557c",
        "published_verdicts": 1,
        "final_artifact_id": 15358268007,
        "final_artifact_zip_digest_reported_by_upload": "0bb017fb143132baa15fcbf8a9bb6c4e7a6594bdf9c1f143345a21d9dae1ea5a"
    },
    "conclusion": "The cache repair has progressed beyond startup: thirty shard jobs completed successfully, while twenty-two were running and twelve queued. A complete shard ran through its final publish and Stop sequence and uploaded a nonempty accepted-verdict artifact. No failed job was observed in this snapshot.",
    "scope_limits": [
        "This is an updated status/runtime receipt, not a claim that all 64 shards or the workflow completed.",
        "The sampled accepted-verdict log is evidence of checker activity, not a new independent mathematical or exact-source review of PR80.",
        "No source proof, theorem guard, allowed-axiom policy, dependency pin, worker lease or remote branch was changed.",
        "Prior cold-build/save/readiness and hot reusable-warm evidence remains in the separately frozen original batch_cache_runtime packet.",
        "No eligible unowned compositional closure was identified in the audited new receipts: exact leaves were already merged or undergoing explicit owner integration; the inspected finite parents retained unresolved tails."
    ],
    "files": {name: {"bytes": (root/name).stat().st_size, "sha256": hashlib.sha256((root/name).read_bytes()).hexdigest()} for name in paths}
}
out = root / "OBSERVATION.json"
out.write_text(json.dumps(receipt, indent=2)+"\n")
print(json.dumps({"status": receipt["status"], "shards":counts, "successful_restores":len(restore), "successful_worker_starts":len(started), "receipt_bytes":out.stat().st_size, "receipt_sha256":hashlib.sha256(out.read_bytes()).hexdigest()}))
