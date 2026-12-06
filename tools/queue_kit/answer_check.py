"""The CHECK program for the site's own landing job: tools/site_batch.sh runs `$CHECK commit <workdir> <seq> <commit>`
for each queued file and reads the verdict from the last line it prints (tools/site_batch.sh check_one).

  CHECK=tools/answer_check.sh  QUEUE_ANSWER=answers/<stamp>/manifest.jsonl  QUEUE_ANSWER_SHA256=<its sha256>
  (batch-pr.yml sets them in the site lanes from the repository variables QUEUE_ANSWER and QUEUE_ANSWER_SHA256;
  unset, nothing changes). The manifest is read from main as the job's checkout WS holds it.

For a file the verified answer covers, the verdict comes from the answer; for every other file, and whenever the answer
cannot apply, it runs the site's own checker, unchanged: tools/batch_check.sh commit with the same arguments.
The answer applies only when all of these hold:
  - the manifest on main has the sha256 the maintainer pinned after `tools/queue_run.py verify`;
  - <commit> adds exactly one file, and that path is not on <commit>'s parent (gate 2 sees main as it is now);
  - at <commit>'s parent, every checker file and catalogue file the answer pinned has the same sha256;
  - every statement or reduction the file imports is in <commit>'s tree;
  - every statement or reduction the file imports is in <commit>'s tree with the blob the check used;
  - the answer's row for this receipt (ref site:<seq>) has this path and sha256, and is accepted at gate 5, or
    rejected at gate 3 or 5 for a reason that does not depend on the machine (no timeout, memory or kill);
  - the answer is at most QUEUE_ANSWER_MAX_HOURS old (default 48) by its stamp.
"""
import re
import time
from datetime import datetime, timezone
import hashlib
import json
import os
import subprocess
import sys

TOOLS = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if TOOLS not in sys.path:
    sys.path.insert(0, TOOLS)

from queue_kit.common import module_of, site_imports  # noqa: E402


def out(repo, *args):
    return subprocess.run(["git", "-C", repo, *args], capture_output=True, check=True).stdout


def lookup(argv):
    """The verdict line from the answer, or None when the site's checker must run."""
    ws = os.environ["WS"]
    commit = argv[4]          # argv: answer_check.py commit <workdir> <seq> <commit>
    man_path, pin = os.environ.get("QUEUE_ANSWER", ""), os.environ.get("QUEUE_ANSWER_SHA256", "")
    if not man_path or not pin:
        return None
    raw = out(ws, "show", "HEAD:" + man_path)          # the answer as merged on main (WS is the job's checkout)
    if hashlib.sha256(raw).hexdigest() != pin:
        sys.stderr.write("answer-check: QUEUE_ANSWER does not have the pinned sha256; using the site's checker\n")
        return None
    changes = out(ws, "diff-tree", "--no-commit-id", "-r", "--name-status", commit + "^", commit).decode().splitlines()
    if len(changes) != 1:
        return None
    status, path = changes[0].split("\t", 1)
    if status != "A":
        return None
    pins = json.loads(out(ws, "show", "HEAD:" + os.path.join(os.path.dirname(man_path), "pins.json")))
    for name, digest in pins["checker"].items():
        have = subprocess.run(["git", "-C", ws, "cat-file", "blob", "%s^:%s" % (commit, name)], capture_output=True)
        if (hashlib.sha256(have.stdout).hexdigest() if have.returncode == 0 else "absent") != digest:
            return None
    data = out(ws, "cat-file", "blob", "%s:%s" % (commit, path))
    digest = hashlib.sha256(data).hexdigest()
    stamp = os.path.basename(os.path.dirname(man_path))
    try:
        made = datetime.strptime(stamp, "%Y%m%dT%H%MZ").replace(tzinfo=timezone.utc).timestamp()
    except ValueError:
        return None
    if time.time() - made > 3600 * float(os.environ.get("QUEUE_ANSWER_MAX_HOURS", "48")):
        return None
    tree = {}
    for line in out(ws, "ls-tree", "-r", commit, "--", "statements", "reductions").decode().splitlines():
        meta, p = line.split("\t", 1)
        tree[p] = meta.split()[2]
    for line in raw.decode("utf-8").splitlines():
        row = json.loads(line)
        if row.get("ref") != "site:%s" % argv[3]:
            continue
        if row["path"] != path or row["sha256"] != digest:
            return None
        if any(tree.get(p) != b for p, b in (row.get("prereqs") or {}).items()):
            return None
        if any(m not in {module_of(p) for p in tree} for m in site_imports(data.decode("utf-8", "replace"))):
            return None
        if row["decision"] == "land" and row["gate"] == "5":
            return {"verdict": "accepted", "reason": row["reason"]}
        if row["decision"] == "reject" and row["gate"] in ("3", "5") and not RESOURCE.search(row["reason"]):
            return {"verdict": "rejected", "reason": row["reason"]}
        return None
    return None


RESOURCE = re.compile(r"timed? ?out|time limit|memory|resources|killed", re.I)


def main(argv):
    if len(argv) == 5 and argv[1] == "commit":
        try:
            v = lookup(argv)
        except Exception as exc:  # noqa: BLE001: any failure here means the site's own checker decides
            sys.stderr.write("answer-check: %s; using the site's checker\n" % exc)
            v = None
        if v is not None:
            print(json.dumps(v))
            return 0
    tool = os.path.join(TOOLS, "batch_check.sh")          # the default CHECK of tools/site_batch.sh
    os.execvp("bash", ["bash", tool] + argv[1:])


if __name__ == "__main__":
    sys.exit(main(sys.argv))
