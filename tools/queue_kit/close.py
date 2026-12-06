"""close (maintainer): close the pull requests the merged answer decided, at GitHub's pace.

  tools/queue_run.py close --repo OWNER/NAME --answer answers/<stamp> --commit SHA [--execute] [--gap 9] [--per-hour 400] [--no-comment]

Reads answers/<stamp>/close-list.jsonl from the maintainer's checkout. Without --execute nothing is sent: the plan
(pull request, comment) is printed and kept in close-plan.jsonl. With --execute each pull request gets one comment
(what happened to its file, with a link to the landing commit) and is closed: two writes, serial, at least --gap seconds
apart and at most --per-hour writes per hour. Before its writes, each pull request is read once: it is left open when it
is closed already, its head moved since the snapshot, or its title starts with [batch] or [infra]. The run stops at the first refusal (HTTP 403 or 429, a secondary rate
limit); a server error (5xx) is followed by one read of the pull request's state, and the run goes on only if the write
took effect. Each write that took effect is logged in SCRATCH/close-done.jsonl; the same command run again skips them
and continues. What is left is in close-pending.jsonl.
"""
import json
import os
import re
import subprocess
import time
from typing import Callable, Dict, List

from .common import log, read_jsonl, write_jsonl

REFUSED = re.compile(r"\b(403|429)\b|secondary rate|rate limit|abuse detection", re.I)
SERVER = re.compile(r"\b5[0-9][0-9]\b|internal server error|bad gateway|timed? ?out", re.I)


def comment(row: Dict, repo: str, commit: str) -> str:
    link = "https://github.com/%s/commit/%s" % (repo, commit)
    lines = []
    for f in row["files"]:
        d = f["decision"]
        if d == "landed":
            lines.append("`%s` is already on main (%s)." % (f["path"], f["reason"]))
        elif d == "superseded":
            lines.append("`%s`: an earlier filing for this path passed (%s)." % (f["path"], f["reason"]))
        else:
            lines.append("`%s` was not accepted: %s." % (f["path"], f["reason"]))
    lines.append("Closed with the queue run recorded in %s." % link)
    return "\n\n".join(lines)


class Pacer:
    def __init__(self, gap: float, per_hour: int, clock: Callable[[], float] = time.time, sleep: Callable[[float], None] = time.sleep):
        self.gap, self.per_hour, self.clock, self.sleep, self.sent = gap, per_hour, clock, sleep, []

    def wait(self) -> None:
        """Block until one more write keeps both limits: the gap since the last write and the writes in the last hour."""
        while True:
            now = self.clock()
            self.sent = [t for t in self.sent if now - t < 3600]
            if self.sent and now - self.sent[-1] < self.gap:
                self.sleep(self.gap - (now - self.sent[-1]))
            elif len(self.sent) >= self.per_hour:
                self.sleep(3600 - (now - self.sent[0]))
            else:
                self.sent.append(now)
                return


def gh(args: List[str], exe: str, data: str = None) -> subprocess.CompletedProcess:
    return subprocess.run([exe] + args, input=data, capture_output=True, text=True)


def state(n: int, repo: str, exe: str) -> Dict:
    res = gh(["pr", "view", str(n), "--repo", repo, "--json", "state,comments,headRefOid,title"], exe)
    return json.loads(res.stdout) if res.returncode == 0 else {}


def _logged(path: str, pr: int, step: str) -> None:
    with open(path, "a", encoding="utf-8") as fh:
        fh.write(json.dumps({"pr": pr, "step": step}) + "\n")


def run(args) -> int:
    rows = [r for r in read_jsonl(os.path.join(args.repo_dir, args.answer, "close-list.jsonl")) if r["close"]]
    plan = [{"pr": r["pr"], "head": r.get("head", ""), "comment": "" if args.no_comment else comment(r, args.repo, args.commit)}
            for r in rows]
    os.makedirs(args.run, exist_ok=True)
    write_jsonl(os.path.join(args.run, "close-plan.jsonl"), plan)
    if not args.execute:
        log("close: dry; %d pull requests would close (%d writes). Plan: %s" % (
            len(plan), len(plan) * (1 if args.no_comment else 2), os.path.join(args.run, "close-plan.jsonl")))
        return 0
    pace = Pacer(args.gap, args.per_hour)
    done_log = os.path.join(args.run, "close-done.jsonl")
    done_steps = {(d["pr"], d["step"]) for d in (read_jsonl(done_log) if os.path.exists(done_log) else [])}
    done = 0
    skipped = []
    for i, p in enumerate(plan):
        st = state(p["pr"], args.repo, args.gh)
        why = ("not open" if st.get("state") != "OPEN" else
               "head moved since the snapshot" if p.get("head") and st.get("headRefOid") != p["head"] else
               "a [batch] or [infra] pull request" if str(st.get("title", "")).startswith(("[batch]", "[infra]")) else "")
        if why:
            skipped.append({"pr": p["pr"], "why": why})
            continue
        steps = ([] if args.no_comment else [(["pr", "comment", str(p["pr"]), "--repo", args.repo, "--body-file", "-"], p["comment"])])
        steps.append((["pr", "close", str(p["pr"]), "--repo", args.repo], None))
        for cmd, data in steps:
            if (p["pr"], cmd[1]) in done_steps:
                continue
            pace.wait()
            res = gh(cmd, args.gh, data)
            if res.returncode == 0:
                _logged(done_log, p["pr"], cmd[1])
                continue
            err = (res.stderr or "") + (res.stdout or "")
            if REFUSED.search(err):
                log("close: GitHub refused (%s); stopped after %d pull requests" % (err.strip()[:120], done))
                write_jsonl(os.path.join(args.run, "close-pending.jsonl"), plan[i:])
                return 75
            if SERVER.search(err):
                st = state(p["pr"], args.repo, args.gh)
                if (cmd[1] == "close" and st.get("state") == "CLOSED") or (
                        cmd[1] == "comment" and any(c.get("body", "").strip() == (data or "").strip() for c in st.get("comments", []))):
                    _logged(done_log, p["pr"], cmd[1])
                    continue
            log("close: #%d failed (%s); stopped after %d pull requests" % (p["pr"], err.strip()[:120], done))
            write_jsonl(os.path.join(args.run, "close-pending.jsonl"), plan[i:])
            return 1
        done += 1
    write_jsonl(os.path.join(args.run, "close-pending.jsonl"), [])
    write_jsonl(os.path.join(args.run, "close-skipped.jsonl"), skipped)
    log("close: %d pull requests closed, %d left open (close-skipped.jsonl)" % (done, len(skipped)))
    return 0
