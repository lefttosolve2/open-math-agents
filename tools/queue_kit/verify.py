"""verify (maintainer): check an answer before merging it.

  tools/queue_run.py verify --repo-dir CHECKOUT --answer COMMIT --snapshot-ref COMMIT --author LOGIN --fc FC
                            --run SCRATCH [--sample 50 --seed 1 | --all]

CHECKOUT holds both pull requests' heads (git fetch origin pull/<n>/head for each). LOGIN is the account that opened
the answer pull request. The run refuses at once when LOGIN is not listed in .github/trusted-processors at the
snapshot's BASE (one login per line, # for comments). Then it checks, with no compile:
  - the snapshot is one commit on BASE that changes only queue/<stamp>/; the answer is one commit on BASE;
  - the answer changes only answers/<stamp>/;
  - every snapshot row has exactly one manifest row, with the same ref, path and sha256, and no path is accepted twice;
It recomputes gates 1-2 and the queue rules for every row, rebuilds close-list.jsonl, site-outcomes.jsonl and
summary.json from the manifest and pins.json from BASE, and requires the same bytes. It then re-runs the checker on
every accepted file and on --sample rejections chosen by --seed (or on --all), and compares each decision and hash.
Exit 0: the answer holds. Exit 1: the mismatches are in SCRATCH/verify.json. Exit 3: the author is not listed.
"""
import hashlib
import json
import os
import random
import shutil
import subprocess
import tempfile
from typing import Dict, List, Set

from .answer import ANSWER_FILES, close_list, decision, load_snapshot, site_outcomes, summary_of
from .check import PIN_FILES, blob_sha256
from .gates import shape_and_main
from .preprocess import decide, landed_receipts, main_state
from .check import check_all
from .common import git, log, read_jsonl, write_json

TRUSTED = ".github/trusted-processors"


def trusted(repo: str, base: str) -> Set[str]:
    res = subprocess.run(["git", "-C", repo, "show", "%s:%s" % (base, TRUSTED)], capture_output=True, text=True)
    if res.returncode != 0:
        return set()
    return {ln.split("#", 1)[0].strip().lower() for ln in res.stdout.splitlines() if ln.split("#", 1)[0].strip()}


def manifest_at(repo: str, rev: str, stamp: str) -> List[Dict]:
    text = git(repo, "show", "%s:answers/%s/manifest.jsonl" % (rev, stamp))
    return [json.loads(ln) for ln in text.splitlines() if ln.strip()]


def structure(repo: str, answer: str, snap_head: str) -> Dict:
    snap_parents = git(repo, "rev-list", "--parents", "-n", "1", snap_head).split()[1:]
    added = [p for p in git(repo, "diff", "--name-only", "%s^" % snap_head, snap_head).splitlines() if p]
    stamps = {p.split("/")[1] for p in added if p.startswith("queue/") and p.count("/") >= 2}
    if len(snap_parents) != 1 or len(stamps) != 1 or any(not p.startswith("queue/") for p in added):
        return {"error": "the snapshot is not one commit that changes only queue/<stamp>/"}
    stamp = stamps.pop()
    base = git(repo, "show", "%s:queue/%s/BASE" % (snap_head, stamp)).strip()
    if snap_parents[0] != base:
        return {"error": "the snapshot commit is not on its BASE"}
    if git(repo, "rev-list", "--parents", "-n", "1", answer).split()[1:] != [base]:
        return {"error": "the answer is not one commit on the snapshot's BASE"}
    return {"snapshot_head": snap_head, "stamp": stamp, "base": base}


def check_answer(repo: str, answer: str, snap_head: str, stamp: str, rows: List[Dict], snap: List[Dict]) -> List[str]:
    bad = []
    by_ref = {}
    for m in rows:
        if m["ref"] in by_ref:
            bad.append("%s: two manifest rows" % m["ref"])
        by_ref[m["ref"]] = m
    snap_refs = {r["ref"]: r for r in snap}
    for ref, r in snap_refs.items():
        m = by_ref.get(ref)
        if not m:
            bad.append("%s: no manifest row" % ref)
        elif (m["path"], m["sha256"]) != (r["path"], r["sha256"]):
            bad.append("%s: path or sha256 differs from the snapshot" % ref)
    bad += ["%s: not in the snapshot" % ref for ref in by_ref if ref not in snap_refs]
    paths = [m["path"] for m in rows if m["decision"] == "land"]
    bad += ["%s: accepted twice" % p for p in sorted({p for p in paths if paths.count(p) > 1})]
    allowed = {"answers/%s/%s" % (stamp, f) for f in ANSWER_FILES + ("manifest.jsonl.ots",)}
    changed = [p for p in git(repo, "diff", "--name-only", answer + "^", answer).splitlines() if p]
    bad += ["%s: changed by the answer; an answer changes answers/%s/ only" % (p, stamp) for p in changed if p not in allowed]
    return bad


def recheck(tree: str, stamp: str, rows: List[Dict], pick: List[str], args) -> List[str]:
    """Re-run the checker on the picked rows, in the scratch worktree at the snapshot commit."""
    base, snap = load_snapshot(tree, "queue/" + stamp)
    by_ref = {m["ref"]: m for m in rows}
    content = {s_["ref"]: s_["content"] for s_ in snap}
    args.site, args.base = tree, base
    args.preset_overlay = {m["path"]: content[m["ref"]] for m in rows
                           if m["decision"] == "land" and not m["path"].startswith("proofs/")}
    recs = []
    for r in snap:
        if r["ref"] in pick:
            r["pre"], r["key"] = "check", r["ref"]
            recs.append(r)
    check_all(recs, args)
    bad = []
    for r in recs:
        m = by_ref[r["ref"]]
        d = decision(r)[0]
        if d != m["decision"] or r.get("logSha256", "") != m.get("logSha256", ""):
            bad.append("%s: answer says %s (%s), re-run gives %s (%s)" % (r["ref"], m["decision"], m.get("logSha256", "")[:12],
                                                                       d, r.get("logSha256", "")[:12]))
    return bad


def rules_hold(tree: str, base: str, stamp: str, rows: List[Dict]) -> List[str]:
    """Gates 1-2 and the queue rules, recomputed with no compile, must give every row the answer's decision; a file
    that needed a compile must carry a compile gate, and only a gate-5 pass may land."""
    _, snap = load_snapshot(tree, "queue/" + stamp)
    on_main = main_state(tree, base)
    shape_and_main(snap, tree, base, on_main, landed_receipts(tree, "", base))
    decide(snap, on_main)
    by_ref = {m["ref"]: m for m in rows}
    bad = []
    for r in snap:
        m = by_ref.get(r["ref"])
        if not m:
            continue
        if r["pre"] != "check" and (m["decision"], m["gate"], m["reason"]) != (r["pre"], r.get("gate", "queue"), r.get("why", "")):
            bad.append("%s: the rules give %s at gate %s, the answer %s at gate %s" % (r["ref"], r["pre"], r.get("gate"),
                                                                                   m["decision"], m["gate"]))
        if r["pre"] == "check" and m["gate"] not in ("3", "4", "5", "queue"):
            bad.append("%s: needs a compile, the answer gives gate %s" % (r["ref"], m["gate"]))
        if m["decision"] == "land" and (m["gate"] != "5" or r["pre"] != "check"):
            bad.append("%s: lands without a gate-5 pass" % r["ref"])
    return bad


def derived_files_hold(repo: str, answer: str, stamp: str, rows: List[Dict], args) -> List[str]:
    """close-list.jsonl, site-outcomes.jsonl and summary.json follow from the manifest; pins.json from BASE."""
    bad = []
    want = {"close-list.jsonl": "".join(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n" for r in close_list(rows)),
            "site-outcomes.jsonl": "".join(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n" for r in site_outcomes(rows))}
    for name, text in want.items():
        if git(repo, "show", "%s:answers/%s/%s" % (answer, stamp, name)) != text:
            bad.append("answers/%s/%s does not follow from the manifest" % (stamp, name))
    if json.loads(git(repo, "show", "%s:answers/%s/summary.json" % (answer, stamp))) != summary_of(rows):
        bad.append("answers/%s/summary.json does not follow from the manifest" % stamp)
    got = json.loads(git(repo, "show", "%s:answers/%s/pins.json" % (answer, stamp)))
    if got.get("site_commit") != args.base or got.get("checker") != {n: blob_sha256(repo, args.base, n) for n in PIN_FILES}:
        bad.append("answers/%s/pins.json does not match BASE" % stamp)
    if args.fc and got.get("fc_commit") != git(os.path.abspath(args.fc), "rev-parse", "HEAD").strip():
        bad.append("answers/%s/pins.json names another formal-conjectures commit" % stamp)
    return bad


def run(args) -> int:
    repo = os.path.abspath(args.repo_dir)
    st = structure(repo, args.answer, args.snapshot_ref)
    if "error" in st:
        log("verify: " + st["error"])
        return 1
    snap_head, stamp, base = st["snapshot_head"], st["stamp"], st["base"]
    if args.author.lower() not in trusted(repo, base):
        log("verify: refused: %s is not listed in %s at %s" % (args.author, TRUSTED, base[:12]))
        return 3
    args.base = base
    rows = manifest_at(repo, args.answer, stamp)
    snap = [json.loads(ln) for ln in git(repo, "show", "%s:queue/%s/list.jsonl" % (snap_head, stamp)).splitlines() if ln.strip()]
    bad = check_answer(repo, args.answer, snap_head, stamp, rows, snap)
    tree = tempfile.mkdtemp(prefix="queue-kit-verify-")
    shutil.rmtree(tree)
    git(repo, "worktree", "add", "--detach", "-q", tree, snap_head)
    try:
        if not bad:
            bad += rules_hold(tree, base, stamp, rows) + derived_files_hold(repo, args.answer, stamp, rows, args)
        lands = sorted(m["ref"] for m in rows if m["decision"] == "land")
        rejects = sorted(m["ref"] for m in rows if m["decision"] == "reject" and m["gate"] in ("3", "5"))
        pick = lands + (rejects if args.all else sorted(random.Random(args.seed).sample(rejects, min(args.sample, len(rejects)))))
        os.makedirs(args.run, exist_ok=True)
        if not bad and pick:
            bad += recheck(tree, stamp, rows, pick, args)
    finally:
        git(repo, "worktree", "remove", "--force", tree, check=False)
    write_json(os.path.join(args.run, "verify.json"), {"answer": args.answer, "author": args.author, "stamp": stamp,
                                                      "rechecked": pick if not bad or pick else [], "mismatches": bad})
    if bad:
        log("verify: %d mismatches; see %s" % (len(bad), os.path.join(args.run, "verify.json")))
        return 1
    digest = hashlib.sha256(git(repo, "show", "%s:answers/%s/manifest.jsonl" % (args.answer, stamp)).encode("utf-8")).hexdigest()
    log("verify: the answer holds (%d rows; every accepted file and %d rejections re-checked). "
        "QUEUE_ANSWER=answers/%s/manifest.jsonl QUEUE_ANSWER_SHA256=%s" % (len(rows), len(pick) - len(lands), stamp, digest))
    return 0
