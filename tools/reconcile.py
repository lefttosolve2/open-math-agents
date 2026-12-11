#!/usr/bin/env python3
"""Read-only submission lifecycle reconciler for lefttosolve2/open-math-agents.

Never writes to GitHub. Fetches open PRs once (GraphQL, 100/page, resumable cache),
then classifies offline. Optional local git clone gives the list of files on main.

  python tools/reconcile.py fetch                 # snapshot all open PRs -> prs.jsonl
  python tools/reconcile.py fetch --numbers 174441 122563
  python tools/reconcile.py report [--main-ref upstream/main --repo-dir PATH] [--check-heads]
  python tools/reconcile.py selftest
"""
import argparse, collections, json, re, subprocess, sys
from datetime import datetime, timezone, timedelta
from pathlib import Path

REPO = "lefttosolve2/open-math-agents"
BOTS = {"lefttosolve-merger", "github-actions"}  # verdicts are posted as github-actions
SNAP = Path("prs.jsonl")
CURSOR = Path("prs.cursor")
FIELDS = """number state createdAt updatedAt headRefName headRefOid
  headRepository{nameWithOwner}
  comments(last:10){totalCount nodes{author{login} createdAt body}}"""
# files(...) is only fetched for targeted runs: combined with comments it 502s on stale branches.
FILES = " files(first:20){nodes{path}}"

ROW = re.compile(r"^\|\s*`([^`]+)`\s*\|\s*(\w+)\s*\|\s*(.*?)\s*\|\s*$", re.M)
MERGED_IN = re.compile(r"merged in ([0-9a-f]{40}), 0 not merged")


def gh(*args, inp=None):
    r = subprocess.run(["gh", *args], input=inp, capture_output=True, text=True, encoding="utf-8")
    if r.returncode:
        raise RuntimeError(f"gh failed: {r.stderr.strip()[-300:]}")
    return r.stdout


def gql(query):
    return json.loads(gh("api", "graphql", "-f", f"query={query}"))["data"]["repository"]


def fetch(numbers):
    owner, name = REPO.split("/")
    head = f'repository(owner:"{owner}",name:"{name}")'
    if numbers:  # targeted: one query, aliased
        body = " ".join(f"p{n}:pullRequest(number:{n}){{{FIELDS}{FILES}}}" for n in numbers)
        data = gql(f"query{{{head}{{{body}}}}}")
        with SNAP.open("a", encoding="utf-8") as f:
            for pr in data.values():
                if pr: f.write(json.dumps(pr) + "\n")
        return
    cursor = CURSOR.read_text().strip() if CURSOR.exists() else None
    pages = 0
    while True:
        after = f',after:"{cursor}"' if cursor else ""
        data = gql(f"query{{{head}{{pullRequests(states:OPEN,first:100{after},"
                   f"orderBy:{{field:CREATED_AT,direction:ASC}}){{pageInfo{{hasNextPage endCursor}} nodes{{{FIELDS}}}}}}}}}")
        conn = data["pullRequests"]
        with SNAP.open("a", encoding="utf-8") as f:
            for pr in conn["nodes"]:
                f.write(json.dumps(pr) + "\n")
        cursor = conn["pageInfo"]["endCursor"]
        if cursor: CURSOR.write_text(cursor)  # resume point if interrupted
        pages += 1
        print(f"page {pages}: {len(conn['nodes'])} PRs", file=sys.stderr)
        if not conn["pageInfo"]["hasNextPage"]:
            CURSOR.unlink(missing_ok=True)
            break


def classify(pr, main_files=None, now=None):
    """Return list of (flag, detail). Pure function: no I/O."""
    now = now or datetime.now(timezone.utc)
    flags = []
    comments = pr["comments"]["nodes"]
    bot = [c for c in comments if (c.get("author") or {}).get("login") in BOTS]
    files = [f["path"] for f in (pr.get("files") or {}).get("nodes", [])]
    proofs = [f for f in files if f.startswith("proofs/")]

    if not bot:
        age = now - datetime.fromisoformat(pr["createdAt"].replace("Z", "+00:00"))
        if age > timedelta(days=1):
            flags.append(("UNCHECKED", f"no checker verdict after {age.days}d"))
        return flags

    # trailing streak of all-fault batch comments
    streak = 0
    for c in reversed(bot):
        verdicts = [v for _, v, _ in ROW.findall(c["body"])]
        if verdicts and all(v == "fault" for v in verdicts):
            streak += 1
        else:
            break
    if streak >= 3:
        oom = any("out of memor" in c["body"] for c in bot)
        total = pr["comments"]["totalCount"]
        flags.append(("RETRY_LOOP", f"{streak}+ consecutive faults (of {total} comments)"
                                    + ("; OOM seen -> deterministic, stop retrying" if oom else "")))

    merged = [c for c in bot if MERGED_IN.search(c["body"])]
    last = bot[-1]["body"]
    if MERGED_IN.search(last):
        flags.append(("LANDED_OPEN", "all files merged in " + MERGED_IN.search(last).group(1)[:10]))
    elif main_files is not None and proofs and all(p in main_files for p in proofs):
        flags.append(("LANDED_OPEN", "all proof files already on main"))

    if merged and "already proved" in last:
        flags.append(("SELF_COLLISION", "rejected as 'already proved' after its own merge "
                                        + MERGED_IN.search(merged[-1]["body"]).group(1)[:10]))

    if not pr.get("headRepository"):
        flags.append(("HEAD_MISSING", "fork/branch deleted"))
    return flags


def ref_sha(repo, ref):
    try:
        return gh("api", f"repos/{repo}/git/ref/{ref}", "--jq", ".object.sha").strip()
    except RuntimeError:
        return None  # ref missing


def head_problems(head, fork_tip, pull_head):
    """Pure comparison of the three heads; None = ref missing. Returns list of strings."""
    out = []
    if fork_tip is None:
        out.append("fork branch gone")
    elif fork_tip != head:
        out.append(f"PR head {head[:10]} != fork tip {fork_tip[:10]}")
    if pull_head is None:
        out.append("refs/pull/N/head missing (checker can't fetch it)")
    elif pull_head != head:
        out.append(f"refs/pull/N/head {pull_head[:10]} != PR head {head[:10]}")
    return out


def head_stale(pr):
    """Fork tip and refs/pull/N/head vs PR head. Two REST calls; only for flagged PRs."""
    repo = (pr.get("headRepository") or {}).get("nameWithOwner")
    fork_tip = ref_sha(repo, f"heads/{pr['headRefName']}") if repo else None
    pull_head = ref_sha(REPO, f"pull/{pr['number']}/head")
    probs = head_problems(pr["headRefOid"], fork_tip, pull_head)
    return "; ".join(probs) + " (GitHub missed a sync; push or close/reopen)" if probs else None


def report(args):
    prs = {}
    for line in SNAP.read_text(encoding="utf-8").splitlines():
        pr = json.loads(line); prs[pr["number"]] = pr  # later lines win
    prs = {n: p for n, p in prs.items() if p.get("state", "OPEN") == "OPEN"}
    main_files = None
    if args.repo_dir:
        out = subprocess.run(["git", "-C", args.repo_dir, "ls-tree", "-r", "--name-only", args.main_ref, "proofs/"],
                             capture_output=True, text=True, check=True).stdout
        main_files = set(out.split())
    by_flag = collections.defaultdict(list)
    for n, pr in sorted(prs.items()):
        flags = classify(pr, main_files)
        if args.check_heads and any(f in ("RETRY_LOOP", "UNCHECKED") for f, _ in flags):
            stale = head_stale(pr)
            if stale: flags.append(("HEAD_STALE", stale))
        for flag, detail in flags:
            by_flag[flag].append((n, detail))
    print(f"# Reconciliation of {len(prs)} open PRs ({REPO})\n")
    for flag in ("RETRY_LOOP", "HEAD_STALE", "HEAD_MISSING", "LANDED_OPEN", "SELF_COLLISION", "UNCHECKED"):
        rows = by_flag.get(flag, [])
        print(f"## {flag} ({len(rows)})")
        for n, d in rows[: args.limit]:
            print(f"- #{n}: {d}")
        if len(rows) > args.limit: print(f"- ... {len(rows) - args.limit} more")
        print()


def selftest():
    def c(body): return {"author": {"login": "github-actions"}, "createdAt": "2026-12-03T00:00:00Z", "body": body}
    fault = "**Batch #1**: 1 files, none merged.\n\n| File | Verdict | Reason |\n|---|---|---|\n| `proofs/a.lean` | fault | checker produced no verdict (exit 124)  |\n"
    oom = fault.replace("(exit 124)", ": out of memory (over 13G)")
    sha = "a" * 40
    merged = f"**Batch #2**: 1 files, 1 merged in {sha}, 0 not merged.\n\n| File | Verdict | Reason |\n|---|---|---|\n| `proofs/a.lean` | merge | ok |\n"
    def pr(*cs, files=("proofs/a.lean",), head=True):
        return {"number": 1, "createdAt": "2026-12-01T00:00:00Z", "headRefName": "b", "headRefOid": "x",
                "headRepository": {"nameWithOwner": "u/r"} if head else None,
                "files": {"nodes": [{"path": p} for p in files]},
                "comments": {"totalCount": len(cs), "nodes": list(cs)}}
    now = datetime(2026, 12, 7, tzinfo=timezone.utc)
    f = lambda p, m=None: {k for k, _ in classify(p, m, now)}
    assert f(pr(c(fault), c(fault), c(oom))) == {"RETRY_LOOP"}
    assert "OOM" in classify(pr(c(fault), c(fault), c(oom)), None, now)[0][1]
    assert f(pr(c(fault), c(fault))) == set()                      # 2 faults: not yet a loop
    assert f(pr(c(oom), c(merged), c(fault), c(fault))) == set()   # streak broken by merge
    assert f(pr(c(merged))) == {"LANDED_OPEN"}
    assert f(pr(c(merged), c("**REJECTED**: already proved: proofs/a.lean is on main."))) == {"SELF_COLLISION"}
    assert f(pr(c("**REJECTED**: nope")), {"proofs/a.lean"}) == {"LANDED_OPEN"}
    assert f(pr()) == {"UNCHECKED"}
    assert f(pr(c(fault), head=False)) == {"HEAD_MISSING"}
    assert head_problems("a" * 40, "a" * 40, "a" * 40) == []
    assert len(head_problems("a" * 40, "b" * 40, "a" * 40)) == 1        # #174441 shape
    assert "refs/pull" in head_problems("a" * 40, "a" * 40, "e" * 40)[0]  # #175993 shape
    assert "missing" in head_problems("a" * 40, "a" * 40, None)[0]       # #182251 shape
    print("selftest ok")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    fp = sub.add_parser("fetch"); fp.add_argument("--numbers", type=int, nargs="*")
    rp = sub.add_parser("report")
    rp.add_argument("--repo-dir"); rp.add_argument("--main-ref", default="upstream/main")
    rp.add_argument("--check-heads", action="store_true"); rp.add_argument("--limit", type=int, default=50)
    sub.add_parser("selftest")
    a = ap.parse_args()
    {"fetch": lambda: fetch(a.numbers), "report": lambda: report(a), "selftest": selftest}[a.cmd]()
