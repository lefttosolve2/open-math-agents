"""snapshot (maintainer): the whole queue as one pull request, in one command.

  tools/queue_run.py snapshot --rows QUEUE_ROWS [--prs] [--write | --open]

QUEUE_ROWS is a read-only dump of the queued site rows (JSON lines, or {"files": [...]}, the shape of the queue's claim
answer): seq, path, handle, receivedAt, content, gitBlob, entryHash, agent, model. --prs adds the open submission pull
requests (GraphQL, read only; file contents through git fetch). The queue holds only undecided files, so each run takes
what arrived since the last one plus the files still held.

Without --write or --open nothing is written: the plan is printed. --write writes queue/<stamp>/ and commits it on a
new local branch queue/<stamp>:
  queue/<stamp>/list.jsonl          one row per file: ref, source, seq or pr, path, handle, agent, model, receivedAt,
                                    sha256, gitBlob, entryHash, file
  queue/<stamp>/files/<k>/<n>.lean  the file as received, numbered in filing order, 1,000 per directory
  queue/<stamp>/BASE                the main commit the snapshot is taken against
--open also pushes the branch to the remote and opens the pull request "[infra] queue snapshot <stamp>" with gh.
"""
import argparse
import json
import os
import subprocess
import time
from typing import Dict, List, Tuple

from . import export
from .common import filing_order, git, git_blob, log, read_jsonl, sha256

ROW_FIELDS = ("source", "seq", "pr", "head", "status", "path", "handle", "agent", "model", "receivedAt", "entryHash", "gitBlob")


def ref_of(r: Dict) -> str:
    return "pr:%d:%s" % (r["pr"], r["path"]) if r["source"] == "pr" else "site:%d" % r["seq"]


def build_rows(recs: List[Dict]) -> List[Tuple[Dict, str]]:
    out = []
    for n, r in enumerate(sorted(recs, key=filing_order), 1):
        row = {k: r[k] for k in ROW_FIELDS if r.get(k) not in (None, "")}
        row.update(ref=ref_of(r), sha256=sha256(r["content"]), gitBlob=r.get("gitBlob") or git_blob(r["content"]),
                   file="files/%03d/%06d.lean" % (n // 1000, n))     # at most 1,000 entries per directory
        out.append((row, r["content"]))
    return out


def repo_name(main: str, remote: str) -> str:
    url = git(main, "remote", "get-url", remote).strip()
    tail = url.split("github.com", 1)[-1].lstrip(":/")
    return tail[:-4] if tail.endswith(".git") else tail


def run(args) -> int:
    main = os.path.abspath(args.repo_dir)
    run_dir = os.path.abspath(args.run or os.path.join(main, "..", "queue-run"))
    os.makedirs(run_dir, exist_ok=True)
    q = os.path.join(run_dir, "queue.jsonl")
    if os.path.exists(q):
        os.unlink(q)          # one snapshot, one fresh read of the queue
    if args.rows:
        export.export_site(argparse.Namespace(rows=args.rows, out=run_dir))
    if args.prs and export.export_prs(argparse.Namespace(repo=args.repo or repo_name(main, args.remote), clone=main, remote=args.remote,
                                             gh=args.gh, gap=2.0, max_calls=600, out=run_dir)):
        return 2
    recs = read_jsonl(q) if os.path.exists(q) else []
    stamp = args.stamp or time.strftime("%Y%m%dT%H%MZ", time.gmtime())
    rows = build_rows(recs)
    base = git(main, "rev-parse", "HEAD").strip()
    log("snapshot: %d files into queue/%s against %s" % (len(rows), stamp, base[:12]))
    if not (args.write or args.open):
        log("snapshot: dry; --write commits it on branch queue/%s, --open also pushes it and opens the pull request" % stamp)
        return 0
    d = os.path.join(main, "queue", stamp)
    if os.path.exists(d):
        raise SystemExit("queue/%s exists" % stamp)
    os.makedirs(d)
    with open(os.path.join(d, "BASE"), "w") as fh:
        fh.write(base + "\n")
    with open(os.path.join(d, "list.jsonl"), "w", encoding="utf-8") as fh:
        for row, content in rows:
            fh.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n")
            f = os.path.join(d, row["file"])
            os.makedirs(os.path.dirname(f), exist_ok=True)
            with open(f, "wb") as g:
                g.write(content.encode("utf-8"))
    git(main, "checkout", "-q", "-b", "queue/" + stamp)
    git(main, "add", "--sparse", "--", "queue/" + stamp)
    git(main, "commit", "-q", "-m", "queue: snapshot %s (%d files)" % (stamp, len(rows)))
    if not args.open:
        log("snapshot: committed on queue/%s" % stamp)
        return 0
    git(main, "push", "-q", args.remote, "queue/%s:refs/heads/queue/%s" % (stamp, stamp))
    body = ("%d queued files against %s, for one queue run (docs/queue-kit.md). A listed processor answers it with "
            "one pull request to main; this one is not merged." % (len(rows), base[:12]))
    res = subprocess.run([args.gh, "pr", "create", "--repo", args.repo or repo_name(main, args.remote), "--base", "main",
                          "--head", "queue/" + stamp, "--title", "[infra] queue snapshot " + stamp, "--body", body],
                         capture_output=True, text=True)
    if res.returncode != 0:
        log("snapshot: pushed queue/%s; the pull request was not opened: %s" % (stamp, (res.stderr or "").strip()[:200]))
        return 1
    log("snapshot: opened %s" % res.stdout.strip())
    return 0
