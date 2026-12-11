"""Filing order: an earlier open submission of the same file, from another author, goes first, in every lane.

The batch job (tools/batch_pr.sh) and the site's lanes (tools/site_batch.sh) already let an earlier open pull request,
batch or site receipt from another author go first. The merger (tools/verdict_one.sh) did not: a fresh single-file pull
request that checked quickly was merged ahead of earlier submissions of the same file still waiting (a batch, or a pull
request whose check had not run yet), and took the first solve (issue #219053). This file is the one definition of a
pull request's filing time and files, for the merger, for the published list of open pull requests (so the batch job
and the site's lanes compare the same time) and for the batch job's own time.

FILING TIME of a pull request: when its current content was filed into main's queue, by GitHub's clock, never the
author's: the latest of its opening, its last reopening, its last retargeting (base change) and the push of its current
head. The push time is GitHub's: the opening time while the pull request still has its one first commit and was never
force-pushed, or the time of the force push that made the current head. Any other history (commits pushed onto it, a
force push followed by more commits) has no server time: the merger then uses when it first saw that head (the end of
the listing that first showed it, every 15 minutes: an upper bound), and the batch job takes the same time from the
site's list (the merger publishes it with the head it is for).
So a placeholder opened early and pushed later with someone else's proof does not keep its early place, and neither
does a pull request closed and reopened, or retargeted to main.

FILES of a pull request: GitHub's list of the files it changes (up to 3,000), read once for each pull request and head,
keeping those that can land (new submission files, changed proofs: as batch_pr.sh). Never its title or description. A
pull request not titled [batch] with more than one file, or a [batch] with more than BATCH_MAX (200), cannot land any
(verdict_one.sh, batch_pr.sh): its files are not read and it holds nothing.

WARM-UP: switched on over many open pull requests none of which is read yet, the unread ones hold nothing in the
merger (and are not "unresolved" for the other lanes, which keep matching them by title, as before) until a refresh
reads all it set out to read (filing/ready); known earlier submissions hold from the start. Reads go batches
first, then oldest first, at most OMA_FILING_POINTS GraphQL points a refresh (1,000) and never below
OMA_FILING_MIN_BUDGET points left (2,000, more than the merger's own listing needs). What may change without a new head (title,
base, reopening, retargeting) is read again whenever the listing shows the pull request updated.

Commands:
  refresh <merger root> <open_all.jsonl> <listing start, unix> <listing end, unix>
      After each listing of the open pull requests (merger_loop.sh, publish_pending). Reads the details of every pull
      request and head not read before, and again those updated since (GraphQL, 30 pull requests a call, within
      OMA_FILING_READ_SECONDS, 240, and while the GraphQL budget lasts), keeps them per pull request and head
      (<root>/filing/heads.json) and the first sighting of each head (filing/seen.tsv), both saved with the merger's
      state, and writes filing/open.json: every open pull request with its author, head, filing time, files (null
      while not read yet), whether it is out (not into main, or [infra]/[site]) and whether the merger rejected it at
      that head; and filing/listed (the listing's end: merger_loop.sh filing_held).
  since <merger root>
      {"<number>": {"since": "<filing time>", "r": <rejected at its head>, "f": "<its one file>", "h": "<head>"}} for
      publish_pending: the "since" the site's list of open pull requests shows and its view=earliest orders by, so
      tools/batch_pr.sh and tools/site_batch.sh compare filing times too; "f" (a single pull request's one file) makes
      view=earliest match its file, not its title; "h" the head a first-sighting time is for. {"x": 1}: out, holds
      nothing; {"u": 1}: not read yet (unresolved, for at most OMA_FILING_STALE_GO).
  check <filing dir> <path> <author> <number> <head> [<now>]
      First line "filed <time>": this pull request's filing time (tools/site_receipt.sh compares it with the receipts';
      now when not known). Then "clear"; or "earlier <number> <head> <time>" for each earlier open pull request (single
      or batch) from another author, not rejected at its head, whose files include <path>, oldest first; or "unknown
      <reason>" when that cannot be decided yet (no listing, this head not listed and read yet, an open pull request
      opened before this filing whose files are not read yet): held, asked again after the next listing. When the
      listings have failed for OMA_FILING_STALE_GO seconds (7200; from the merger's start when there is none yet), or
      a head has stayed unread that long, what cannot be decided goes ahead ("late ..." lines, logged), but every
      known earlier submission still holds. An
      earlier submission holds for at most OMA_FILING_HOLD_HOURS (120, as SITE_MISSING_HOLD_HOURS) after its filing
      time: one whose check never runs cannot hold a problem for good (the merger gives verdicts oldest pull request
      first, so one that has a check is decided long before).
  filed <repo> <number> <head>
      For tools/batch_pr.sh: "<time>" (this pull request's filing time by GitHub's clock) or "now <floor>" when it has
      none (then the later of the merger's first sighting, from the site's list, and <floor>: its opening, reopening
      or retargeting). Fails when the pull request is not at <head>.
"""
import json
import os
import re
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

HEAD_RE = re.compile(r"[0-9a-f]{40}")
PATH_RE = re.compile(r"(proofs|reductions|statements)/[A-Za-z0-9_.'-]{1,200}\.lean")
SKIP_TITLE = re.compile(r"^[\s\x00-\x1f\x7f]*\[(infra|site)\]", re.I)   # never merged as submissions (verdict_one.sh)
BATCH_TITLE = re.compile(r"^[\s\x00-\x1f\x7f]*\[batch\]", re.I)
LIFE = """number headRefOid baseRefName title createdAt author{login __typename}
  commits{totalCount}
  pushes: timelineItems(itemTypes:[HEAD_REF_FORCE_PUSHED_EVENT], last:1){totalCount nodes{... on HeadRefForcePushedEvent{createdAt afterCommit{oid}}}}
  reopens: timelineItems(itemTypes:[REOPENED_EVENT], last:1){nodes{... on ReopenedEvent{createdAt}}}
  retargets: timelineItems(itemTypes:[BASE_REF_CHANGED_EVENT], last:1){nodes{... on BaseRefChangedEvent{createdAt}}}"""
# (first page of 30 files: most pull requests have one, and a page of 100 costs about three times the points)
DETAILS = LIFE + "\n  files(first:30){totalCount nodes{path changeType} pageInfo{hasNextPage endCursor}}"
# GraphQL points: below OMA_FILING_MIN_BUDGET left (2,000: more than the merger's own listing of every open pull
# request needs, one point a page of 100), or past OMA_FILING_POINTS spent in one refresh (1,000: about 4,000 an
# hour), no more reads until the next listing


def iso(t):
    return datetime.fromtimestamp(int(t), timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def unix(s):
    try:
        return int(datetime.strptime(s, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc).timestamp())
    except (TypeError, ValueError):
        return None


def env_int(name, default):
    v = os.environ.get(name, "")
    return int(v) if v.isdigit() else default


def write_whole(path, text):
    tmp = path.with_name(f".{path.name}.{os.getpid()}")
    tmp.write_text(text)
    os.replace(tmp, path)


def gh_graphql(query, timeout=120, partial=False, **variables):
    """One GraphQL call through the caller's gh (the merger's exported function and token, or plain gh). partial: an
    answer with errors (a pull request deleted since the listing: NOT_FOUND) still gives the parts that came back."""
    args = ["api", "graphql", "-f", "query=" + query]
    for k, v in variables.items():
        args += ["-F" if isinstance(v, int) else "-f", f"{k}={v}"]
    p = subprocess.run(["bash", "-c", 'gh "$@"', "_", *args], capture_output=True, text=True, timeout=max(1, timeout))
    try:
        d = json.loads(p.stdout)
    except ValueError:
        d = {}
    data = d.get("data") if isinstance(d, dict) else None
    if d.get("errors") if isinstance(d, dict) else False:
        print(f"filing order: GitHub GraphQL errors: {json.dumps(d['errors'])[:200]}", file=sys.stderr)
        if not (partial and isinstance(data, dict)):
            raise RuntimeError("GitHub GraphQL errors")
        # (a partial answer: only a pull request not found is an expected gap; anything else is a failed read)
        # an error inside one pull request's answer (any field) makes that answer unusable: its alias is "bad"; an
        # error with no such path, a failed read of everything
        if not isinstance(d["errors"], list):
            raise RuntimeError("GitHub GraphQL errors")
        bad, other = set(), False
        for e in d["errors"]:
            if not isinstance(e, dict):
                raise RuntimeError("GitHub GraphQL errors")
            path = e.get("path")
            if e.get("type") == "NOT_FOUND" and isinstance(path, list) and len(path) == 2 and path[0] == "repository":
                continue
            if not (isinstance(path, list) and len(path) >= 2 and path[0] == "repository" and isinstance(path[1], str)):
                raise RuntimeError("GitHub GraphQL errors")
            bad.add(path[1])
            other = True
        data = {**data, "_other_errors": other, "_bad": sorted(bad)}
    elif p.returncode != 0 or not isinstance(data, dict):
        raise RuntimeError(f"GitHub GraphQL failed: {p.stderr.strip()[:200]}")
    return data


def push_time(pr):
    """GitHub's time for the push of the current head, or None (no server time for it)."""
    head = pr.get("headRefOid")
    pushes = pr.get("pushes") or {}
    last = (pushes.get("nodes") or [None])[-1]
    if (pushes.get("totalCount") or 0) == 0:
        return unix(pr.get("createdAt")) if (pr.get("commits") or {}).get("totalCount") == 1 else None
    if last and (last.get("afterCommit") or {}).get("oid") == head:
        return unix(last.get("createdAt"))
    return None


def floor_time(pr):
    """The latest of opening, last reopening and last retargeting: no filing is earlier."""
    t = [unix(pr.get("createdAt")) or 0]
    for k in ("reopens", "retargets"):
        node = ((pr.get(k) or {}).get("nodes") or [None])[-1]
        if node:
            t.append(unix(node.get("createdAt")) or 0)
    return max(t)


def landable(node, batch):
    """A file that can land as a submission: a new file under proofs/, reductions/ or statements/, or a changed proof
    (a shorter one), as verdict_one.sh (added, or modified proofs/) and batch_pr.sh (git diff --no-renames: A, or M
    under proofs/; a rename's or a copy's new path is an A there, so it counts in a [batch] only). Not a type change
    (CHANGED) or a deletion."""
    path, change = node.get("path") or "", node.get("changeType") or ""
    new = ("ADDED", "RENAMED", "COPIED") if batch else ("ADDED",)
    return bool(PATH_RE.fullmatch(path)) and (change in new or (change == "MODIFIED" and path.startswith("proofs/")))


def all_files(repo, number, pr, deadline, budget):
    """The pull request's files that can land (landable), every page (GitHub lists at most 3,000), or None when it
    cannot land any as a submission anyway: a pull request not titled [batch] with more than one file (verdict_one.sh
    merges single files only), or a [batch] with more than the batch job's BATCH_MAX files (200: it lands none of
    them); so its many files are not read, and it holds nothing."""
    files = pr["files"]
    batch = bool(BATCH_TITLE.match(pr.get("title") or ""))
    if files["totalCount"] > (env_int("BATCH_MAX", 200) if batch else 1):
        return None
    out = [n for n in files["nodes"]]
    page = files["pageInfo"]
    owner, name = repo.split("/", 1)
    while page["hasNextPage"]:
        left = deadline - time.time()
        if left < 5:
            raise RuntimeError("out of time for its files: read at the next listing")
        if budget["low"]:
            raise RuntimeError("GraphQL budget low: its files are read at the next listing")
        q = ("query($o:String!,$r:String!,$n:Int!,$c:String!){repository(owner:$o,name:$r){pullRequest(number:$n){"
             "headRefOid files(first:100,after:$c){nodes{path changeType} pageInfo{hasNextPage endCursor}}}}}")
        q = q.replace("){repository", "){rateLimit{remaining cost} repository", 1)
        d = gh_graphql(q, timeout=int(left), o=owner, r=name, n=number, c=page["endCursor"])
        note_budget(budget, d)
        d = d["repository"]["pullRequest"]
        if d["headRefOid"] != pr["headRefOid"]:
            raise RuntimeError("head moved while its files were read")
        out += d["files"]["nodes"]
        page = d["files"]["pageInfo"]
    # (the batch job counts a rename twice, its deletion and its addition: past BATCH_MAX it lands nothing)
    if batch and len(out) + sum(1 for n in out if n.get("changeType") == "RENAMED") > env_int("BATCH_MAX", 200):
        return None
    return [n["path"] for n in out if landable(n, batch)]


def note_budget(budget, d):
    rl = (d.get("rateLimit") or {}) if isinstance(d, dict) else {}
    remaining, cost = rl.get("remaining"), rl.get("cost")
    budget["spent"] += cost if isinstance(cost, int) else 1
    why = None
    if isinstance(remaining, int) and remaining < env_int("OMA_FILING_MIN_BUDGET", 2000):
        why = f"GraphQL budget low ({remaining} left)"
    elif budget["spent"] >= env_int("OMA_FILING_POINTS", 1000):
        why = f"{budget['spent']} GraphQL points spent in this refresh"
    if why and not budget["low"]:
        budget["low"] = True
        print(f"filing order: {why}: the rest is read at the next listing", file=sys.stderr)


def read_details(repo, numbers, deadline, files, budget):
    """number -> GraphQL details (files: with every submission file), for as many as fit before the deadline and the
    GraphQL budget (OMA_FILING_MIN_BUDGET points left, OMA_FILING_POINTS spent, or the merger's budget_low file: stop until the next listing). A pull
    request that does not come back (deleted since the listing) or does not read is left out: read at the next one."""
    owner, name = repo.split("/", 1)
    out = {}
    for i in range(0, len(numbers), 30):
        left = deadline - time.time()
        if left < 5 or budget["low"] or budget["file"].exists():
            budget["stopped"] = True
            break
        part = numbers[i:i + 30]
        q = "query($o:String!,$r:String!){rateLimit{remaining cost} repository(owner:$o,name:$r){%s}}" % " ".join(
            f"p{n}: pullRequest(number:{n}){{{DETAILS if files else LIFE}}}" for n in part)
        try:
            d = gh_graphql(q, timeout=int(left), partial=True, o=owner, r=name)
            note_budget(budget, d)
            repo_d = d.get("repository")
            if not isinstance(repo_d, dict):
                raise RuntimeError("GitHub GraphQL answered without the repository")
            if d.get("_other_errors"):
                budget["stopped"] = True   # (what came back whole is used; the rest is read again, and warm-up goes on)
            for alias in d.get("_bad") or ():
                repo_d.pop(alias, None)   # (an answer with an error inside: not kept, read again at the next listing)
        except (RuntimeError, ValueError, subprocess.TimeoutExpired) as e:
            print(f"filing order: {e}", file=sys.stderr)
            budget["stopped"] = True
            break
        for n in part:
            pr = repo_d.get(f"p{n}")
            if not isinstance(pr, dict):
                continue
            if files:
                try:
                    pr["allFiles"] = all_files(repo, n, pr, deadline, budget)
                except (RuntimeError, ValueError, KeyError, TypeError, subprocess.TimeoutExpired) as e:
                    print(f"filing order: #{n}: {e}", file=sys.stderr)
                    if "head moved" not in str(e):   # (moved: read at the next listing, not a stop)
                        budget["stopped"] = True
                    continue
            out[n] = pr
    return out


def read_seen(path):
    """(pr, head) -> first sighting (unix)."""
    seen = {}
    try:
        lines = path.read_text().splitlines()
    except OSError:
        return seen
    for line in lines:
        f = line.split("\t")
        if len(f) == 3 and f[0].isdigit() and HEAD_RE.fullmatch(f[1]) and f[2].isdigit():
            seen[(int(f[0]), f[1])] = int(f[2])
    return seen


def rejected_heads(root):
    """number -> heads the merger rejected (in rejected.txt, with the decision marker done/pr.<n>.<head>)."""
    try:
        numbers = set((root / "rejected.txt").read_text().split())
    except OSError:
        return {}
    out = {}
    try:
        for e in os.scandir(root / "done"):
            m = re.fullmatch(r"pr\.([0-9]+)\.([0-9a-f]{40})", e.name)
            if m and m[1] in numbers:
                out.setdefault(int(m[1]), set()).add(m[2])
    except OSError:
        pass
    return out


def life(pr):
    """What may change without a new head (title, base, reopening, retargeting), and the push time, from GitHub."""
    a = pr.get("author") or {}
    by = a.get("login") or ""
    if a.get("__typename") == "Bot" and by and not by.endswith("[bot]"):
        by += "[bot]"
    return {"by": by, "base": pr.get("baseRefName"), "title": (pr.get("title") or "")[:200], "push": push_time(pr),
            "floor": floor_time(pr)}


def refresh(root, open_all, start, end):
    root, start, end = Path(root), int(start), int(end)
    fdir = root / "filing"
    fdir.mkdir(parents=True, exist_ok=True)
    repo = os.environ["REPO"]
    seen = read_seen(fdir / "seen.tsv")
    try:
        recs = json.loads((fdir / "heads.json").read_text())   # "<number>:<head>" -> what GitHub said of it
        if not isinstance(recs, dict):
            raise ValueError
    except (OSError, ValueError):
        recs = {}
    try:
        old = json.loads((fdir / "open.json").read_text())
    except (OSError, ValueError):
        old = {}
    listed = {}
    with open(open_all) as f:
        for line in f:
            try:
                row = json.loads(line)
            except ValueError:
                continue
            n, head, created = row.get("number"), row.get("head"), unix(row.get("created_at"))
            if type(n) is int and isinstance(head, str) and HEAD_RE.fullmatch(head) and created is not None:
                listed[n] = (head, created, row.get("base"), row.get("updated_at"), str(row.get("title") or ""))
    key = lambda n: f"{n}:{listed[n][0]}"
    deadline = time.time() + env_int("OMA_FILING_READ_SECONDS", 240)
    budget = {"low": False, "file": root / "budget_low", "spent": 0, "stopped": False}
    into_main = lambda n: listed[n][2] in (None, "main")   # (the listing's base: older listings do not say)
    # heads not read yet (into main): everything, files included; heads read before whose pull request changed since
    # (its updatedAt in the listing moved: a reopening, retargeting, new title): what may change without a new head,
    # and everything again when its base changed (its files are against the new base) or it is now titled [batch]
    # with files not read (many files, not a batch then)
    # (batches first: a batch whose head has no server time needs its own row read; then oldest first, as verdicts go)
    want = sorted((n for n in listed if key(n) not in recs and into_main(n)),
                  key=lambda n: (not BATCH_TITLE.match(listed[n][4]), n))
    # (pull requests read before and changed since go first, batches first: cheap, and a known earlier submission must
    # not stop holding, nor a batch lose its published row, while tens of thousands of new ones are read)
    again = sorted((n for n in listed if key(n) in recs and listed[n][3] and recs[key(n)].get("updated") != listed[n][3]),
                   key=lambda n: (not BATCH_TITLE.match(recs[key(n)]["title"]), n))
    reread = []
    for n, pr in read_details(repo, again, deadline, False, budget).items():
        r = recs[key(n)]
        if pr.get("headRefOid") != listed[n][0]:
            continue
        new = life(pr)
        # base changed (its files are against the new base), or it changed between [batch] and a single pull
        # request (a single one's files are kept only when it has one file): its files are read again
        if new["base"] != r["base"] or bool(BATCH_TITLE.match(new["title"])) != bool(BATCH_TITLE.match(r["title"])):
            del recs[key(n)]
            if into_main(n):
                reread.append(n)
            continue
        r.update(new, updated=listed[n][3])
    got = read_details(repo, reread + want, deadline, True, budget)
    for n, pr in got.items():
        if pr.get("headRefOid") == listed[n][0]:   # (else pushed again since the listing: read at the next one)
            recs[key(n)] = {**life(pr), "files": pr["allFiles"], "updated": listed[n][3]}
    rejected = rejected_heads(root)
    old_prs = old.get("prs") if isinstance(old, dict) and isinstance(old.get("prs"), dict) else {}
    prs, new_seen = {}, {}
    for n, (head, created, base, _, _t) in listed.items():   # (_: updated_at in the listing)
        first = seen.get((n, head), end)   # first sighting: the end of the listing that first showed it
        if base in (None, "main"):
            new_seen[(n, head)] = first   # (not while into another branch: retargeted to main later, first seen then)
        d = recs.get(key(n))
        if d is not None and ((_ and d.get("updated") and _ != d["updated"]) or (base == "main" and d["base"] != "main")):
            d = None   # changed since it was read (reopened, retargeted, retitled?) and not read again yet: unknown
        entry = {"head": head, "created": created, "seen": first}
        if d is None:
            if base is not None and base != "main":
                entry["out"] = True   # not into main: verdict_one.sh never merges it (known from the listing)
            entry["files"] = None
        else:
            if (base is not None and base != "main") or d["base"] != "main" or SKIP_TITLE.match(d["title"]):
                entry["out"] = True   # not a submission into main: verdict_one.sh never merges it
            push = d["push"] if d["push"] is not None else first
            entry.update(by=d["by"], filed=max(push, d["floor"]), files=d["files"] or [],
                         batch=bool(BATCH_TITLE.match(d["title"])), sighted=d["push"] is None)
        if entry["files"] is None and not entry.get("out"):
            # unread since when: the earlier listing's time if it was unread at this head then too, else this one's
            # (a pull request read before whose details changed starts a fresh wait, not its old first sighting)
            o = old_prs.get(str(n))
            u = o.get("unread") if isinstance(o, dict) and o.get("head") == head and o.get("files") is None and not o.get("out") else None
            entry["unread"] = u if isinstance(u, int) else end
        if head in rejected.get(n, ()):
            entry["rejected"] = True
        prs[str(n)] = entry
    live = {key(n) for n in listed}
    recs = {k: v for k, v in recs.items() if k in live}
    write_whole(fdir / "heads.json", json.dumps(recs, separators=(",", ":")))
    write_whole(fdir / "seen.tsv", "".join(f"{n}\t{h}\t{t}\n" for (n, h), t in sorted(new_seen.items())))
    started = old.get("started") if isinstance(old, dict) and isinstance(old.get("started"), int) else start
    # WARM-UP: until every open pull request into main is read, unread ones hold nothing in the merger and are not
    # "unresolved" for the other lanes (which match them by title, as before), so switching on over tens of thousands
    # of open pull requests pauses nothing; known earlier submissions hold from the start.
    unread = sum(1 for v in prs.values() if v["files"] is None and not v.get("out"))
    # (filing/ready is the one record of it; ready once a refresh read everything it set out to read without stopping
    # for time, budget or an error: what is still unread then was pushed again or deleted since the listing)
    ready = (fdir / "ready").exists() or unread == 0 or not budget["stopped"]
    if ready and not (fdir / "ready").exists():
        write_whole(fdir / "ready", f"{end}\n")
        print(f"filing order: every open pull request read: warm-up over, unread pull requests now hold")
    write_whole(fdir / "open.json", json.dumps({"asof": start, "end": end, "started": started, "ready": ready, "prs": prs},
                                               separators=(",", ":")))
    write_whole(fdir / "listed", f"{end}\n")   # (merger_loop.sh filing_held: a listing since a hold releases it)
    print(f"filing order: {len(prs)} open pull requests, {len(got)} heads read now, {len(again)} changed, {unread} not "
          f"read yet{'' if ready else ' (warming up: they hold nothing yet)'}, {budget['spent']} GraphQL points; "
          f"listing {iso(start)} to {iso(end)}")


def since(root):
    now, stale_go = int(time.time()), env_int("OMA_FILING_STALE_GO", 7200)
    try:
        data = json.loads((Path(root) / "filing/open.json").read_text())
        prs, ready = data["prs"], bool(data.get("ready"))
    except (OSError, ValueError, KeyError, TypeError):
        prs, ready = {}, False
    out = {}
    for k, v in prs.items():
        if not isinstance(v, dict):
            continue
        if v.get("out"):
            out[k] = {"x": 1}   # not a submission into main: holds nothing back (the site's view=earliest skips it)
        elif not isinstance(v.get("filed"), int):
            # not read yet: its files are unknown (view=earliest lists it as unresolved, the batch job waits for it),
            # for at most OMA_FILING_STALE_GO after its first sighting, as check() (then matched by its title only)
            # (warming up: no wait for them, but the site's view=earliest still matches them by their title, as before the
            # filing order, so the other lanes keep main's order meanwhile)
            if not ready:
                out[k] = {}
            else:
                out[k] = {"u": 1} if now - int(v.get("unread", v.get("seen", now))) <= stale_go else {}
        else:
            files = v.get("files") or []
            if not v.get("batch") and len(files) != 1:
                out[k] = {"x": 1}   # a single pull request without exactly one submission file: never merged as one
                continue
            out[k] = {"since": iso(v["filed"]), "r": bool(v.get("rejected"))}
            if not v.get("batch"):
                out[k]["f"] = files[0]   # the site's view=earliest then matches it by its file, not its title
            if v.get("sighted"):
                out[k]["h"] = v["head"]   # a filing time from the merger's first sighting: for this head only
    print(json.dumps(out, separators=(",", ":")))


def check(fdir, path, author, pr, head, now=None):
    fdir = Path(fdir)
    now = int(now) if now else int(time.time())
    hold = env_int("OMA_FILING_HOLD_HOURS", 120) * 3600
    stale_go = env_int("OMA_FILING_STALE_GO", 7200)
    if not PATH_RE.fullmatch(path) or not pr.isdigit() or not HEAD_RE.fullmatch(head):
        return [f"filed {iso(now)}", "unknown bad arguments"]
    try:
        data = json.loads((fdir / "open.json").read_text())
        asof, prs, ready = int(data["asof"]), data["prs"], bool(data.get("ready"))
        if not isinstance(prs, dict):
            raise ValueError
    except (OSError, ValueError, KeyError, TypeError):
        try:
            started = int((fdir / "started").read_text().split()[0])
        except (OSError, ValueError, IndexError):
            started = now
        if now - started > stale_go:
            return [f"filed {iso(now)}", f"late no listing of the open pull requests since {iso(started)}"]
        return [f"filed {iso(now)}", "unknown no listing of the open pull requests yet"]
    late = now - asof > stale_go
    notes, me = [], prs.get(pr)
    mine = isinstance(me, dict) and me.get("head") == head
    if mine and isinstance(me.get("filed"), int):
        filed = me["filed"]
    elif mine and (not ready or now - int(me.get("unread", me.get("seen", now))) > stale_go):
        # listed for hours but not read (or not read again since it changed): then (an upper bound) stands
        filed = max(int(me.get("seen", now)), int(me.get("unread", 0)))
        notes.append(f"late this head has not been read since {iso(filed)}: taken as filed then" if ready else
                     f"late warming up, this head is not read yet: taken as filed {iso(filed)}")
    elif not mine and late:
        filed = now
        notes.append(f"late this head is not in the listings (last {iso(asof)}): taken as filed now")
    else:
        what = "read" if mine else "listed and read"
        return [f"filed {iso(now)}", f"unknown this head is not {what} yet (last listing {iso(asof)})"]
    me_by = author.lower()
    earlier, unknown, late_unread = [], [], []
    for k, o in prs.items():
        if k == pr or not k.isdigit() or not isinstance(o, dict) or o.get("rejected") or o.get("out"):
            continue
        if o.get("files") is None:   # not read yet: author, time and files unknown; opened after this filing: later
            if int(o.get("created", 0)) > filed:
                continue
            if not ready or now - int(o.get("unread", o.get("seen", now))) > stale_go:
                late_unread.append(k)
            else:
                unknown.append(k)
            continue
        if str(o.get("by", "")).lower() == me_by:
            continue
        of = int(o["filed"])
        if (of, int(k)) >= (filed, int(pr)) or now - of >= hold or path not in o["files"]:
            continue
        earlier.append((of, int(k), o["head"]))
    if late_unread:   # one line, however many
        u = sorted(late_unread, key=int)
        notes.append(f"late {len(u)} earlier pull request{'s' * (len(u) > 1)} not read "
                     f"{'yet (warming up)' if not ready else f'for {stale_go // 3600} h'}, not waited for: #"
                     f"{', #'.join(u[:5])}{' and more' if len(u) > 5 else ''}")
    out = [f"filed {iso(filed)}"] + notes + [f"earlier {k} {h} {iso(t)}" for t, k, h in sorted(earlier)]
    if unknown:
        u = sorted(unknown, key=int)
        out.append(f"unknown the files of #{', #'.join(u[:5])}{' and more' if len(u) > 5 else ''} are not read yet")
    if not earlier and not unknown:
        out.append("clear")
    return out


def filed_of(repo, number, head):
    owner, name = repo.split("/", 1)
    q = "query($o:String!,$r:String!,$n:Int!){repository(owner:$o,name:$r){pullRequest(number:$n){%s}}}" % LIFE
    pr = gh_graphql(q, o=owner, r=name, n=int(number))["repository"]["pullRequest"]
    if not isinstance(pr, dict) or pr.get("headRefOid") != head:
        raise RuntimeError(f"#{number} is not at {head[:12]} on GitHub")
    p = push_time(pr)
    return f"now {iso(floor_time(pr))}" if p is None else iso(max(p, floor_time(pr)))


def main(argv):
    try:
        if len(argv) == 5 and argv[0] == "refresh":
            refresh(*argv[1:])
        elif len(argv) == 2 and argv[0] == "since":
            since(argv[1])
        elif len(argv) in (6, 7) and argv[0] == "check":
            print("\n".join(check(*argv[1:])))
        elif len(argv) == 4 and argv[0] == "filed":
            print(filed_of(*argv[1:]))
        else:
            print(__doc__.split("Commands:")[1], file=sys.stderr)
            return 2
    except (RuntimeError, OSError, ValueError, KeyError, TypeError, subprocess.TimeoutExpired) as e:
        print(f"filing order: {e}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
