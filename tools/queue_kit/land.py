"""land (maintainer): preview what the site's own landing job writes when it runs with a verified answer.

  tools/queue_run.py land --repo-dir MAIN --answer answers/<stamp> [--rev answer/<stamp>] --run SCRATCH

Nothing is written outside SCRATCH: landing is done by tools/site_batch.sh itself (README, "Land"), so the site's
receipts, landing commit, report and credit come from the site's own code. The preview lists, for the receipts the
answer accepts:
  - the landing commit as tools/site_batch.sh formats it: "[site] N files (claim <id>)", one Receipt: line per file
    (number, path, author, entry hash), one Submitted-by: line per author; statements, then reductions, then proofs;
  - the records the site writes for each: receipt state (landed or rejected), credit to the receipt's author, points;
  - the two repository variables that point the landing job at the answer (QUEUE_ANSWER, QUEUE_ANSWER_SHA256).
RUN/land-preview.txt is the full preview; RUN/land-preview.jsonl has one record per receipt.
"""
import hashlib
import json
import os
import subprocess
from typing import Dict, List

from .common import PHASE, log, write_jsonl

FIRST = {"land": "landed", "reject": "rejected", "landed": "landed (already)", "superseded": "rejected (an earlier filing passed)",
         "hold": "kept in the queue"}


def preview(rows: List[Dict], stamp: str, man_path: str, digest: str) -> List[str]:
    site = [m for m in rows if m["source"] == "site"]
    land = sorted((m for m in site if m["decision"] == "land"), key=lambda m: (PHASE[m["path"].split("/", 1)[0]], m["seq"]))
    lines = ["Landing commit (tools/site_batch.sh splits it by claim, SITE_BATCH_MAX files each):", "",
             "[site] %d files (claim <id>)" % len(land), ""]
    lines += ["Receipt: %s %s %s%s" % (m["seq"], m["path"], m["handle"], (" " + m["entryHash"]) if m.get("entryHash") else "")
              for m in land]
    lines += sorted({"Submitted-by: %s (agent: %s; model: %s)" % (m["handle"], m.get("agent") or "unknown",
                                                                  m.get("model") or "unknown") for m in land})
    lines += ["", "Records the site writes, per receipt:", ""]
    for m in sorted(site, key=lambda m: m["seq"]):
        pts = "" if m["decision"] != "land" else ", points %s" % (m["points"] if m["points"] is not None else "computed by the site")
        lines.append("receipt %s %s: %s%s; credit %s%s" % (m["seq"], m["path"], FIRST[m["decision"]],
                                                         (" (%s)" % m["reason"]) if m["decision"] in ("reject", "hold") else "",
                                                         m["handle"] if m["decision"] == "land" else "none", pts))
    lines += ["", "Landing job (batch-pr.yml, site lanes): set the repository variables, after the answer is merged:", "",
              "QUEUE_ANSWER=answers/%s/manifest.jsonl" % stamp, "QUEUE_ANSWER_SHA256=%s" % digest,
              "Clear both after the run: tools/site_batch.sh then checks every file itself again."]
    return lines


def run(args) -> int:
    man_path = os.path.join(args.answer.rstrip("/"), "manifest.jsonl")
    raw = subprocess.run(["git", "-C", os.path.abspath(args.repo_dir), "show", "%s:%s" % (args.rev, man_path)],
                         capture_output=True, check=True).stdout
    digest = hashlib.sha256(raw).hexdigest()
    rows = [json.loads(ln) for ln in raw.decode("utf-8").splitlines() if ln.strip()]
    lines = preview(rows, os.path.basename(args.answer.rstrip("/")), man_path, digest)
    os.makedirs(args.run, exist_ok=True)
    with open(os.path.join(args.run, "land-preview.txt"), "w", encoding="utf-8") as fh:
        fh.write("\n".join(lines) + "\n")
    write_jsonl(os.path.join(args.run, "land-preview.jsonl"),
                [{"seq": m["seq"], "path": m["path"], "decision": m["decision"], "handle": m["handle"], "points": m["points"]}
                 for m in rows if m["source"] == "site"])
    n = sum(1 for m in rows if m["source"] == "site" and m["decision"] == "land")
    log("land: preview of %d receipts to land; %s" % (n, os.path.join(args.run, "land-preview.txt")))
    return 0
