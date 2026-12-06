"""answer (processor): check a queue snapshot and write the answer as one commit.

  tools/queue_run.py answer --repo-dir CHECKOUT --snapshot queue/<stamp> --fc FC --run SCRATCH [--lanes 12]
                            [--write --name LOGIN --email LOGIN@users.noreply.github.com]

CHECKOUT is the repository at the snapshot pull request's head: main at queue/<stamp>/BASE plus the snapshot directory.
The run refuses when anything but queue/<stamp>/ differs from BASE: the checker, the data and the merged statements are
the maintainer's own, at BASE. Gates run in the site's order with the site's tools (README, "Gates").

Output (in SCRATCH/answers/<stamp>/; with --write also one commit on BASE, on a new local branch answer/<stamp>, made
with git plumbing: the checkout's files and HEAD do not change):
  answers/<stamp>/manifest.jsonl     one row per snapshot file: ref, path, sha256, decision, gate, reason, logSha256,
                                     credit and points
  answers/<stamp>/pins.json          site commit, formal-conjectures commit, Lean toolchain, checker file hashes, kit
  answers/<stamp>/close-list.jsonl   pull requests that can close, with the reason for each file
  answers/<stamp>/site-outcomes.jsonl  one outcome per site receipt (landed, rejected or kept)
  answers/<stamp>/summary.json       counts by decision; held files by cause (statement pending first)
The answer names files by their sha256 in the snapshot and never places them at proofs/, reductions/ or statements/:
the site's own landing job puts them there, so each author keeps the credit (README, "Land").
The answer pull request targets main and adds answers/<stamp>/ only; check-proof.yml does not run on it.
Same snapshot and same pins give byte-identical files and the same commit id: rows carry no time, host or duration,
and the commit takes the snapshot commit's date. Timings and logs stay in SCRATCH.
"""
import json
import os
import subprocess
from typing import Dict, List, Tuple

from . import __version__
from .check import check_all
from .common import filing_order, git, log, module_of, site_imports, write_json, write_jsonl
from .gates import shape_and_main
from .points import Table
from .preprocess import decide, landed_receipts, main_state

CLOSABLE = {"reject", "superseded", "landed"}   # a superseded proof stays open: the shorter-proof rule may take it
ANSWER_FILES = ("manifest.jsonl", "pins.json", "close-list.jsonl", "site-outcomes.jsonl", "summary.json")
OUTCOME = {"land": "accepted", "landed": "landed", "reject": "rejected", "superseded": "superseded", "hold": "kept"}


def load_snapshot(repo: str, snap: str) -> Tuple[str, List[Dict]]:
    d = os.path.join(repo, snap)
    base = open(os.path.join(d, "BASE")).read().strip()
    recs = []
    with open(os.path.join(d, "list.jsonl"), encoding="utf-8") as fh:
        for line in fh:
            if not line.strip():
                continue
            row = json.loads(line)
            raw = open(os.path.join(d, row["file"]), "rb").read()
            try:
                row["content"] = raw.decode("utf-8")
            except UnicodeDecodeError:
                row["content"], row["notUtf8"] = raw.decode("utf-8", "replace"), True
            recs.append(row)
    return base, recs


def only_snapshot_changed(repo: str, base: str, snap: str) -> None:
    changed = [p for p in git(repo, "diff", "--name-only", base, "HEAD").splitlines() if p]
    other = [p for p in changed if not p.startswith(snap.rstrip("/") + "/")]
    if other:
        raise SystemExit("refused: the checkout differs from BASE outside %s (%s)" % (snap, ", ".join(other[:5])))


def decision(r: Dict) -> Tuple[str, str, str]:
    """(decision, gate, reason). Gates: 1 shape, 2 already on main, 3 lint, 4 pin, 5 compile and axioms, queue (the
    queue's own order: an earlier filing, a receipt already landed, a prerequisite not landed)."""
    pre = r.get("pre")
    if pre != "check":
        return pre, r.get("gate", "queue"), r.get("why", "")
    v, why = r.get("verdict"), r.get("reason") or ""
    gate = "3" if why.startswith("lint") else "4" if "formal-conjectures checkout" in why else "5"
    if v == "accepted":
        return "land", "5", why
    if v == "rejected":
        return "reject", gate, why
    if v == "superseded":
        return "superseded", "queue", why
    return "hold", gate if v == "fault" else "queue", why


def prereq_blobs(recs: List[Dict], on_main: Dict[str, str]) -> None:
    """For each checked file, the git blob of every statement or reduction it imports, as the check saw it: from BASE,
    or the file that passed in this run. tools/answer_check.sh applies the answer only where the landing tree holds
    the same blobs."""
    paths = {module_of(p): p for p in on_main if module_of(p)}
    passed = {r["path"]: r["blob"] for r in recs if r.get("verdict") == "accepted" and module_of(r["path"])}
    for r in recs:
        need = {}
        for m in site_imports(r.get("content", "")):
            p = next((q for q, b in passed.items() if module_of(q) == m), None) or paths.get(m)
            if p:
                need[p] = passed.get(p) or on_main[p]
        r["prereqs"] = need


def rows(recs: List[Dict], pts: Table) -> List[Dict]:
    out = []
    for r in sorted(recs, key=filing_order):
        d, gate, why = decision(r)
        p, src = pts.for_record(r) if d == "land" else (None, "")
        row = {"ref": r["ref"], "source": r["source"], "path": r["path"], "sha256": r["sha256"], "gitBlob": r["blob"],
               "handle": r.get("handle"), "agent": r.get("agent", "unknown"), "model": r.get("model", "unknown"),
               "receivedAt": r.get("receivedAt"), "decision": d, "gate": gate, "reason": why,
               "logSha256": r.get("logSha256", ""), "points": p, "pointsFrom": src, "prereqs": r.get("prereqs", {})}
        for k in ("seq", "pr", "head", "entryHash"):
            if r.get(k) not in (None, ""):
                row[k] = r[k]
        out.append(row)
    return out


def close_list(man: List[Dict]) -> List[Dict]:
    prs: Dict[int, List[Dict]] = {}
    for m in man:
        if m["source"] == "pr":
            prs.setdefault(m["pr"], []).append(m)
    def closable(m):
        return m["decision"] in CLOSABLE and not (m["decision"] == "superseded" and m["path"].startswith("proofs/"))
    return [{"pr": n, "head": prs[n][0].get("head", ""), "close": all(closable(m) for m in prs[n]),
             "files": [{"path": m["path"], "decision": m["decision"], "reason": m["reason"]} for m in prs[n]]}
            for n in sorted(prs)]


def site_outcomes(man: List[Dict]) -> List[Dict]:
    return [{"seq": m["seq"], "entryHash": m.get("entryHash", ""), "path": m["path"], "outcome": OUTCOME[m["decision"]],
             "decision": m["decision"], "reason": m["reason"]} for m in man if m["source"] == "site"]


def summary_of(man: List[Dict]) -> Dict:
    """Counts by decision, and the held files by cause (statement pending, behind an earlier held filing, fault)."""
    counts: Dict[str, int] = {}
    held: Dict[str, int] = {}
    for m in man:
        counts[m["decision"]] = counts.get(m["decision"], 0) + 1
        if m["decision"] == "hold":
            cause = ("statement pending" if m["reason"].startswith("statement pending")
                     else "behind an earlier held filing" if "keeps the claim" in m["reason"] else "checker fault or not reached")
            held[cause] = held.get(cause, 0) + 1
    return {"files": len(man), "decisions": counts, "held": held}


def write_answer(out: str, stamp: str, man: List[Dict], pins: Dict) -> List[str]:
    d = os.path.join(out, "answers", stamp)
    os.makedirs(d, exist_ok=True)
    write_jsonl(os.path.join(d, "manifest.jsonl"), man)
    write_json(os.path.join(d, "pins.json"), pins)
    write_jsonl(os.path.join(d, "close-list.jsonl"), close_list(man))
    write_jsonl(os.path.join(d, "site-outcomes.jsonl"), site_outcomes(man))
    write_json(os.path.join(d, "summary.json"), summary_of(man))
    return ["answers/%s/%s" % (stamp, f) for f in ANSWER_FILES]


def commit(repo: str, base: str, out: str, stamp: str, paths: List[str], name: str, email: str, n_land: int) -> str:
    """One commit on BASE that adds answers/<stamp>/, dated as the snapshot commit: the same answer, the same id."""
    date = git(repo, "log", "-1", "--format=%cI", "HEAD").strip()
    env = dict(os.environ, GIT_AUTHOR_NAME=name, GIT_AUTHOR_EMAIL=email, GIT_COMMITTER_NAME=name,
               GIT_COMMITTER_EMAIL=email, GIT_AUTHOR_DATE=date, GIT_COMMITTER_DATE=date,
               GIT_INDEX_FILE=os.path.join(out, "answer.index"))
    run = lambda *a, data=None: subprocess.run(["git", "-C", repo, *a], env=env, input=data, capture_output=True,
                                               check=True).stdout.decode().strip()
    run("read-tree", base)
    for p in paths:
        blob = run("hash-object", "-w", "--stdin", data=open(os.path.join(out, p), "rb").read())
        run("update-index", "--add", "--cacheinfo", "100644,%s,%s" % (blob, p))
    tree = run("write-tree")
    sha = run("commit-tree", tree, "-p", base, "-m", "answer: %s (%d files accepted)" % (stamp, n_land))
    run("update-ref", "refs/heads/answer/" + stamp, sha, "")
    os.unlink(os.path.join(out, "answer.index"))
    return sha


def run(args) -> int:
    repo = os.path.abspath(args.repo_dir)
    snap = args.snapshot.rstrip("/")
    stamp = os.path.basename(snap)
    base, recs = load_snapshot(repo, snap)
    only_snapshot_changed(repo, base, snap)
    os.makedirs(args.run, exist_ok=True)
    on_main = main_state(repo, base)
    shape_and_main(recs, repo, base, on_main, landed_receipts(repo, args.receipts_since, base))
    decide(recs, on_main)
    args.site, args.base = repo, base
    summary = check_all(recs, args)
    write_jsonl(os.path.join(args.run, "checks.jsonl"),
                [{"ref": r["ref"], "checks": r.get("checks", [])} for r in recs if r.get("checks")])
    prereq_blobs(recs, on_main)
    man = rows(recs, Table(repo))
    pins = dict(summary["pins"], kit="tools/queue_kit " + __version__, snapshot=snap,
                snapshot_commit=git(repo, "rev-parse", "HEAD").strip(), recheck=args.recheck)
    pins.pop("fc_expected", None)
    n_land = sum(1 for m in man if m["decision"] == "land")
    counts: Dict[str, int] = {}
    for m in man:
        counts[m["decision"]] = counts.get(m["decision"], 0) + 1
    write_json(os.path.join(args.run, "answer.json"), {"counts": counts, "check": summary})
    log("answer: %s" % json.dumps(counts, sort_keys=True))
    write_answer(args.run, stamp, man, pins)
    if not args.write:
        log("answer: dry; with --write the answer is written and committed on branch answer/%s" % stamp)
        return 0
    paths = write_answer(args.run, stamp, man, pins)
    sha = commit(repo, base, args.run, stamp, paths, args.name, args.email, n_land)
    log("answer: committed %s on answer/%s. Next, by hand: push the branch and open one pull request to main titled "
        "\"[infra] queue answer %s\"" % (sha[:12], stamp, stamp))
    return 0
