"""export: the queue as one JSON-lines file, from the two places submissions wait.

  tools/queue_run.py export site --rows DUMP --out RUN      queued site receipts, as the site's queue rows (read-only dump)
  tools/queue_run.py export prs --repo OWNER/NAME --clone DIR --out RUN    open submission pull requests, read-only

A site row carries: seq, path, handle, entryHash, receivedAt, agent, model, content, gitBlob (and optionally
submission, group, points). A DUMP is JSON lines, or one JSON object with "files" (the shape of the queue's claim answer).
Pull requests are listed through GraphQL (100 per call, paced, stops at the first refusal) and their files are read with
git fetch from refs/pull/N/head, so file contents cost no API budget.
"""
import json
import os
import re
import subprocess
import time

from .common import SUB_RE, filing_order, git, git_blob, log, read_jsonl, write_json, write_jsonl

SITE_FIELDS = ("seq", "path", "handle", "receivedAt", "content")

PR_QUERY = """query($owner:String!,$name:String!,$after:String){repository(owner:$owner,name:$name){
pullRequests(states:OPEN,first:100,after:$after,orderBy:{field:CREATED_AT,direction:ASC}){
pageInfo{hasNextPage endCursor}
nodes{number createdAt author{login} headRefOid baseRefName body files(first:30){totalCount nodes{path changeType}}}}}}"""


def _credit_line(body, name):
    """The same reading as the site's ledger (tools/ledger_entry.py credit_line)."""
    m = re.search(r"^\s*" + name + r"\s*:\s*(.+)$", body or "", re.I | re.M)
    if not m:
        return None
    return re.sub(r"[<>`*_\[\]]", "", m.group(1)).strip()[:80] or None


def site_rows(path):
    with open(path, encoding="utf-8") as fh:
        head = fh.read(1)
    if head == "{":
        try:
            with open(path, encoding="utf-8") as fh:
                obj = json.load(fh)
            if isinstance(obj, dict) and isinstance(obj.get("files"), list):
                return obj["files"]
        except ValueError:
            pass
    return read_jsonl(path)


def export_site(args):
    rows = site_rows(args.rows)
    out = []
    for r in rows:
        missing = [f for f in SITE_FIELDS if r.get(f) in (None, "")]
        if missing:
            raise SystemExit("site row %s lacks %s" % (r.get("seq"), ", ".join(missing)))
        rec = {
            "source": "site", "seq": int(r["seq"]), "path": r["path"], "handle": r["handle"],
            "receivedAt": r["receivedAt"], "agent": r.get("agent") or "unknown", "model": r.get("model") or "unknown",
            "content": r["content"], "gitBlob": r.get("gitBlob") or "", "entryHash": r.get("entryHash") or "",
            "submission": r.get("submission") or "", "group": r.get("group") or [],
        }
        if r.get("points") is not None:
            rec["points"] = r["points"]
        out.append(rec)
    return _merge(args.out, "site", out)


def _gh_graphql(gh, owner, name, after):
    cmd = [gh, "api", "graphql", "-f", "query=" + PR_QUERY, "-F", "owner=" + owner, "-F", "name=" + name]
    if after:
        cmd += ["-F", "after=" + after]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        err = (res.stderr or "") + (res.stdout or "")
        if re.search(r"\b(403|429)\b|secondary rate|rate limit|abuse", err, re.I):
            raise RuntimeError("refused: " + err.strip()[:200])
        raise RuntimeError("failed: " + err.strip()[:200])
    return json.loads(res.stdout)["data"]["repository"]["pullRequests"]


def export_prs(args):
    owner, name = args.repo.split("/", 1)
    gap, budget = args.gap, args.max_calls
    prs, after, calls = [], None, 0
    while True:
        if calls >= budget:
            log("stopped at the call budget (%d): the list is partial and nothing is written" % budget)
            return 2
        if calls:
            time.sleep(gap)
        try:
            page = _gh_graphql(args.gh, owner, name, after)
        except RuntimeError as exc:
            log("GitHub %s; stopped: the list is partial and nothing is written" % exc)
            return 2
        calls += 1
        prs += page["nodes"]
        if not page["pageInfo"]["hasNextPage"]:
            break
        after = page["pageInfo"]["endCursor"]
    subs = []
    for p in prs:
        if p.get("baseRefName") not in (None, "main"):
            continue
        files = (p.get("files") or {}).get("nodes") or []
        if not files or (p.get("files") or {}).get("totalCount", len(files)) != len(files):
            continue
        if any(f.get("changeType") not in ("ADDED", "MODIFIED") or not SUB_RE.match(f.get("path", "")) for f in files):
            continue
        subs.append(p)
    # File contents with git, not the API: one fetch per chunk of heads.
    for i in range(0, len(subs), 400):
        chunk = subs[i:i + 400]
        refs = ["+refs/pull/%d/head:refs/queue-kit/pr/%d" % (p["number"], p["number"]) for p in chunk]
        git(args.clone, "fetch", "--no-tags", "--quiet", args.remote, *refs)
    out = []
    for p in subs:
        login = ((p.get("author") or {}).get("login")) or "ghost"
        for f in p["files"]["nodes"]:
            content = git(args.clone, "show", "%s:%s" % (p["headRefOid"], f["path"]))
            out.append({
                "source": "pr", "pr": int(p["number"]), "path": f["path"], "handle": login,
                "receivedAt": p["createdAt"], "head": p["headRefOid"], "status": "M" if f["changeType"] == "MODIFIED" else "A",
                "agent": _credit_line(p.get("body"), "agent") or "unknown",
                "model": _credit_line(p.get("body"), "model") or "unknown",
                "content": content, "gitBlob": git_blob(content), "entryHash": "",
            })
    log("pull requests: %d open listed in %d calls, %d submission files" % (len(prs), calls, len(out)))
    return _merge(args.out, "pr", out, calls=calls)


def _merge(run, source, recs, calls=0):
    os.makedirs(run, exist_ok=True)
    q = os.path.join(run, "queue.jsonl")
    old = [r for r in (read_jsonl(q) if os.path.exists(q) else []) if r.get("source") != source]
    allr = sorted(old + recs, key=filing_order)
    write_jsonl(q, allr)
    meta_p = os.path.join(run, "export.json")
    meta = json.load(open(meta_p)) if os.path.exists(meta_p) else {}
    meta[source] = {"records": len(recs), "github_calls": calls, "at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}
    write_json(meta_p, meta)
    log("%s: %d records; queue.jsonl holds %d" % (source, len(recs), len(allr)))
    return 0
