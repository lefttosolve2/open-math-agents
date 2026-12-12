"""Build the contributor feed from a complete open-PR census and subsequent GitHub changes."""

import fcntl
import json
import os
import re
import sqlite3
import subprocess
import sys
import time
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path


def utc(second):
    return datetime.fromtimestamp(second, timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


class Deferred(RuntimeError):
    """A later pass can continue after the API or time budget recovers."""


class GitHub:
    def __init__(self, repo, root):
        self.repo = repo
        self.root = root
        self.remaining = 0

    def request(self, *args, body=None, timeout=95, attempts=2, lines=False):
        for attempt in range(attempts):
            if (self.root / "budget_low").exists():
                raise Deferred("merger API budget reserved")
            # Use the same shell function and current App token as the merger.
            p = subprocess.run(["bash", "-c", 'gh "$@"', "_", "api", *args], input=body,
                               capture_output=True, text=True, timeout=timeout)
            if p.returncode == 0:
                if lines:   # --paginate --jq: one JSON value per page
                    return [json.loads(line) for line in p.stdout.splitlines() if line.strip()]
                return json.loads(p.stdout)
            if attempt + 1 == attempts or not any(s in p.stderr.lower() for s in ("http 502", "http 503", "http 504", "timed out")):
                break
            time.sleep(5)
        raise Deferred("incomplete GitHub read")

    def page(self, full, after):
        order = "states:OPEN,orderBy:{field:CREATED_AT,direction:DESC}" if full else "orderBy:{field:UPDATED_AT,direction:DESC}"
        query = """query($owner:String!, $repo:String!, $after:String){
           repository(owner:$owner,name:$repo){pullRequests(first:100,after:$after,ORDER){
             nodes{number fullDatabaseId state title headRefOid createdAt updatedAt author{login __typename}
                   id baseRefName labels(first:100){nodes{name} pageInfo{hasNextPage}}}
             pageInfo{endCursor hasNextPage}}} rateLimit{remaining}}""".replace("ORDER", order, 1)
        owner, name = self.repo.split("/")
        result = self.request("graphql", "--input", "-", body=json.dumps(
            {"query": query, "variables": {"owner": owner, "repo": name, "after": after}}))
        if result.get("errors") or result["data"]["rateLimit"]["remaining"] < 120:
            raise Deferred("partial page or low GraphQL budget")
        self.remaining = result["data"]["rateLimit"]["remaining"]
        return result["data"]["repository"]["pullRequests"]

    def files(self, node_ids):
        query = """query($ids:[ID!]!){nodes(ids:$ids){... on PullRequest{
          id number state baseRefName headRefOid changedFiles files(first:1){nodes{path changeType}}
        }} rateLimit{remaining}}"""
        result = self.request("graphql", "--input", "-", timeout=8, attempts=1, body=json.dumps(
            {"query": query, "variables": {"ids": node_ids}}))
        if not isinstance(result, dict) or result.get("errors"):
            raise Deferred("partial file lookup")
        remaining = result["data"]["rateLimit"]["remaining"]
        nodes = result["data"]["nodes"]
        if type(remaining) is not int or not isinstance(nodes, list):
            raise Deferred("incomplete file metadata")
        self.remaining = remaining
        return nodes

    def review_label(self, number):
        # The issue's labels, never pulls/<n>: reading a pull request makes GitHub compute its mergeability (a test
        # merge written under the repository's write lock). One true or false per page of labels.
        pages = self.request(f"repos/{self.repo}/issues/{number}/labels?per_page=100", "--paginate", "--jq",
                             'if type == "array" then any(.[]; .name == "needs-human-review") else error end',
                             lines=True)
        if not pages or not all(isinstance(value, bool) for value in pages):
            raise Deferred("incomplete GitHub labels")
        return any(pages)


def meta(db, name):
    row = db.execute("SELECT value FROM meta WHERE name=?", (name,)).fetchone()
    return row[0] if row else None


def put(db, name, value):
    db.execute("INSERT OR REPLACE INTO meta VALUES (?,?)", (name, value))


def open_index(path, repo):
    db = sqlite3.connect(path)
    with db:
        db.execute("CREATE TABLE IF NOT EXISTS meta(name TEXT PRIMARY KEY, value TEXT NOT NULL)")
        db.execute("CREATE TABLE IF NOT EXISTS file_titles(pr INTEGER PRIMARY KEY, head TEXT NOT NULL, problem TEXT, kind TEXT)")
        # Standard-title lookups are display-only. Never use their results
        # to rewrite a desk title, even after an edit on the same head.
        db.execute("CREATE TABLE IF NOT EXISTS profile_files(pr INTEGER PRIMARY KEY, head TEXT NOT NULL, problem TEXT, kind TEXT)")
        cols = {row[1] for row in db.execute("PRAGMA table_info(file_titles)")}
        if "kind" not in cols:
            db.execute("ALTER TABLE file_titles ADD COLUMN kind TEXT")
        for table in ("live", "census"):
            db.execute(f"CREATE TABLE IF NOT EXISTS {table}(pr INTEGER PRIMARY KEY, created TEXT NOT NULL, github_id INTEGER NOT NULL, body TEXT NOT NULL)")
        if meta(db, "repo") not in (None, repo):
            raise ValueError("index belongs to another repository")
        put(db, "repo", repo)
    return db


def apply_page(db, table, api, page, cutoff=None, seen=None):
    nodes = page["nodes"]
    info = page["pageInfo"]
    if not isinstance(nodes, list) or not isinstance(info["hasNextPage"], bool):
        raise ValueError("missing GitHub page")
    next_cursor = info["endCursor"] if info["hasNextPage"] else None
    if info["hasNextPage"] and (not nodes or not isinstance(next_cursor, str) or not next_cursor):
        raise ValueError("unfinished GitHub cursor")

    if seen is None:
        seen = set()
    for row in nodes:
        if cutoff and row["updatedAt"] < cutoff:
            # GitHub orders this connection by descending update time. Include all ties.
            return None
        n = row["number"]
        if type(n) is not int or n <= 0 or n in seen:
            raise ValueError("invalid or duplicate pull request")
        seen.add(n)
        if row["state"] in ("CLOSED", "MERGED"):
            db.execute(f"DELETE FROM {table} WHERE pr=?", (n,))
            continue
        if row["state"] != "OPEN":
            raise ValueError("unknown pull request state")
        author = row["author"] or {}
        by = author.get("login")
        if author.get("__typename") == "Bot" and by and not by.endswith("[bot]"):
            by += "[bot]"
        labels = row["labels"]
        review = any(label["name"] == "needs-human-review" for label in labels["nodes"])
        more = labels["pageInfo"]["hasNextPage"]
        reopened = any(label["name"] == "filed-early-reopened" for label in labels["nodes"])
        if more and not review:
            review = api.review_label(n)
            if not isinstance(review, bool):
                raise ValueError("incomplete GitHub labels")
        record = {"number": n, "title": row["title"], "created_at": row["createdAt"], "head": row.get("headRefOid"), "by": by,
                  "review": review, "moreLabels": more}
        # Keep the existing desk title and lookup priority. Standard titles
        # are only routing hints. A profile kind requires a matching file.
        if any(label["name"] == "filed-early" for label in labels["nodes"]):
            record["filedEarly"] = True
        if reopened:
            record["reopened"] = True
        main = row.get("baseRefName") == "main"
        record["offQueue"] = not main or bool(re.match(r"^[\s\x00-\x1f\x7f-\x9f]*\[(infra|site|batch)\]", row["title"], re.I))
        if main and row.get("id") and record["head"]:
            record["profile_node" if title_kind(row["title"]) else "file_node"] = row["id"]
        db.execute(f"INSERT OR REPLACE INTO {table} VALUES (?,?,?,?)",
                   (n, row["createdAt"], int(row["fullDatabaseId"]), json.dumps(record, separators=(",", ":"), ensure_ascii=False)))
    return next_cursor


def advance_census(db, api, now, deadline):
    started = meta(db, "census_start")
    if not started or now - int(started) > 7200:
        with db:
            db.execute("DELETE FROM census")
            put(db, "census_start", now)
            put(db, "census_cursor", "")
    cursor = meta(db, "census_cursor")
    seen = {cursor}
    while cursor != "complete" and time.monotonic() < deadline:
        page = api.page(True, cursor or None)
        with db:
            after = apply_page(db, "census", api, page)
            if after is not None and after in seen:
                raise ValueError("repeated GitHub cursor")
            seen.add(after)
            cursor = after or "complete"
            put(db, "census_cursor", cursor)
    return cursor == "complete"


def apply_changes(db, api, table, watermark, seconds):
    cutoff = utc(watermark - 120)
    deadline = time.monotonic() + seconds
    cursor = None
    cursors = set()
    seen = set()
    while time.monotonic() < deadline:
        cursor = apply_page(db, table, api, api.page(False, cursor), cutoff, seen)
        if cursor is None:
            return
        if cursor in cursors:
            raise ValueError("repeated GitHub cursor")
        cursors.add(cursor)
    raise Deferred("unfinished update window")


def refresh(db, api, now, full_seconds=420, delta_seconds=420):
    last_full = meta(db, "full_at")
    if last_full:
        with db:
            apply_changes(db, api, "live", int(meta(db, "watermark")), delta_seconds)
            put(db, "watermark", now)
        if now - int(last_full) < 4 * 3600:
            return

    # A full reconciliation has its own table. If it takes several passes,
    # the complete live index can still be published between them.
    try:
        if not advance_census(db, api, now, time.monotonic() + full_seconds):
            raise Deferred("initial census will resume on the next pass")
        with db:
            apply_changes(db, api, "census", int(meta(db, "census_start")), delta_seconds)
            db.execute("DELETE FROM live")
            db.execute("INSERT INTO live SELECT * FROM census")
            db.execute("DELETE FROM census")
            db.execute("DELETE FROM meta WHERE name IN ('census_cursor','census_start')")
            put(db, "full_at", now)
            put(db, "watermark", now)
    except (Deferred, subprocess.TimeoutExpired) as exc:
        if not last_full:
            raise
        print(f"pending index: full reconciliation will resume ({exc})", file=sys.stderr)


def title_kind(title):
    """Kind named by a standard title, or None when the title is only a problem id."""
    match = re.match(
        r"^(proof|disproof|statement|reduction|reduce|step|formalize)\s*:\s*(.*)$",
        title or "",
        re.I,
    )
    if not match:
        return None
    prefix, rest = match[1].lower(), match[2].strip()
    if prefix in ("statement", "formalize"):
        return "statement"
    if prefix in ("reduction", "reduce"):
        return "reduction"
    if prefix == "step" or (prefix in ("proof", "disproof") and re.search(r"\.R\d+\.H\d+$", rest)):
        return "step"
    if prefix == "disproof":
        return "disproof"
    return "proof"


def file_kind(path, title=""):
    """Kind from the changed Lean path. A disproof lives under proofs/ and is told apart only by its title."""
    match = re.fullmatch(r"(proofs|reductions|statements)/([A-Za-z0-9_.'-]{1,200})\.lean", path or "")
    if not match:
        return None
    folder, name = match[1], match[2]
    if folder == "statements":
        return "statement"
    if folder == "reductions":
        return "reduction" if re.search(r"^.+\.R(?!0+$)[0-9]{1,2}$", name) else None
    if re.search(r"^.+\.R[0-9]{1,2}\.H[1-4]$", name):
        return "step"
    if re.match(r"^disproof\s*:", title or "", re.I):
        return "disproof"
    return "proof"


def refresh_file_titles(db, api):
    # Preserve the complete feed when optional reads are slow or rate-limited.
    deadline = time.monotonic() + 25
    with db:
        db.execute("DELETE FROM file_titles WHERE pr NOT IN (SELECT pr FROM live)")
        db.execute("DELETE FROM profile_files WHERE pr NOT IN (SELECT pr FROM live)")
    if api.remaining < 200:
        return
    groups_left = 8
    for table, field in (("file_titles", "file_node"), ("profile_files", "profile_node")):
        # An operator can allow one separate profile request when the desk
        # used all eight groups. Never extend the deadline or borrow a desk slot.
        if table == "profile_files" and not groups_left and os.getenv("PENDING_INDEX_PROFILE_HEADROOM") == "1":
            groups_left = 1
        if not groups_left or api.remaining < 200 or time.monotonic() + 8 > deadline:
            return
        # Only the existing desk lookup may serve both projections, never the reverse.
        query = f"""
            SELECT l.pr, json_extract(l.body, '$.head'), json_extract(l.body, '$.{field}'), l.github_id
            FROM live l LEFT JOIN {table} f ON f.pr=l.pr AND f.head=json_extract(l.body, '$.head')
            WHERE (f.pr IS NULL OR f.kind IS NULL) AND json_extract(l.body, '$.{field}') IS NOT NULL"""
        if table == "profile_files":
            query += """ AND NOT EXISTS (SELECT 1 FROM file_titles d WHERE d.pr=l.pr
                          AND d.head=json_extract(l.body, '$.head') AND d.kind IS NOT NULL)"""
        # Rotate the oldest reservation even on an incomplete response. The
        # next seven desk groups still fill in the most recent submissions.
        key = table + "_cursor"
        cursor = int(meta(db, key) or 0)
        pending = db.execute(query + " ORDER BY l.github_id <= ?, l.created, l.github_id LIMIT 35", (cursor,)).fetchall()
        if groups_left > 1 and len(pending) == 35:
            newest = db.execute(query + " ORDER BY l.created DESC, l.github_id DESC LIMIT 280").fetchall()
            seen = set(pending)
            pending.extend([r for r in newest if r not in seen][:245])
        for start in range(0, len(pending), 35):
            if not groups_left or api.remaining < 200 or time.monotonic() + 8 > deadline:
                return
            group = pending[start:start+35]
            if start == 0:
                with db:
                    put(db, key, group[-1][3])
            groups_left -= 1
            expected = {node: (n, head) for n, head, node, _ in group}
            try:
                replies = api.files(list(expected))
                with db:
                    save_files(db, table, replies, expected)
            except (Deferred, KeyError, TypeError, ValueError, OSError, subprocess.TimeoutExpired) as exc:
                print(f"pending index: file lookups will resume ({exc})", file=sys.stderr)
                return


def save_files(db, table, replies, expected):
    if not isinstance(replies, list):
        return
    counts = Counter(r["id"] for r in replies if isinstance(r, dict) and isinstance(r.get("id"), str))
    for row in replies:
        if not isinstance(row, dict) or not isinstance(row.get("id"), str) or counts[row["id"]] != 1:
            continue
        got = expected.get(row["id"])
        if type(row.get("number")) is not int or not got or got != (row.get("number"), row.get("headRefOid")):
            continue
        count = row.get("changedFiles")
        if row.get("state") != "OPEN" or row.get("baseRefName") != "main" or type(count) is not int or count < 0:
            continue
        problem = None
        kind = ""
        if count == 1:
            connection = row.get("files")
            files = connection.get("nodes") if isinstance(connection, dict) else None
            if not isinstance(files, list) or len(files) != 1 or not isinstance(files[0], dict):
                continue
            path, change = files[0].get("path"), files[0].get("changeType")
            if not isinstance(path, str) or change not in ("ADDED","MODIFIED","DELETED","RENAMED","COPIED","CHANGED","UNCHANGED"):
                continue
            match = re.fullmatch(r"(proofs|reductions|statements)/([A-Za-z0-9_.'-]{1,200})\.lean", path)
            if match and (change == "ADDED" or (match[1] == "proofs" and change == "MODIFIED")):
                problem = match[2]
                kind = file_kind(path) or ""
        db.execute(f"INSERT OR REPLACE INTO {table} VALUES (?,?,?,?)", (row["number"], row["headRefOid"], problem, kind))


def write_rows(db, path):
    temp = path.with_suffix(".part")
    with temp.open("w") as output:
        # GitHub orders equal creation timestamps by the underlying PR database ID.
        # Concurrently opened PRs can receive repository numbers in a different order.
        for body, problem, kind, profile_problem, profile_kind in db.execute("""
                SELECT l.body, f.problem, f.kind, p.problem, p.kind FROM live l
                LEFT JOIN file_titles f ON f.pr=l.pr AND f.head=json_extract(l.body, '$.head')
                LEFT JOIN profile_files p ON p.pr=l.pr AND p.head=json_extract(l.body, '$.head')
                ORDER BY l.created DESC, l.github_id DESC"""):
            row = json.loads(body)
            # Strip legacy title-derived kinds. Older rows without base
            # evidence regain their kind on the next change or full census.
            changed = row.pop("kind", None) is not None
            if problem is not None and row.get("file_node"):
                row["title"] = problem
                changed = True
            if row.get("profile_node") and kind is None:
                problem, kind = profile_problem, profile_kind
            if problem and kind and row.get("offQueue") is False:
                # The path is stable for this head. Polarity is a title hint
                # only and may change without a new commit.
                if kind in ("proof", "step", "disproof"):
                    kind = file_kind(f"proofs/{problem}.lean", row["title"])
                elif kind == "reduction":
                    kind = file_kind(f"reductions/{problem}.lean")
                if kind in ("proof", "step", "disproof", "statement", "reduction"):
                    row["kind"] = kind
                    if row.get("profile_node"):
                        row["profileId"] = problem
                    changed = True
            if changed:
                body = json.dumps(row, separators=(",", ":"), ensure_ascii=False)
            output.write(body + "\n")
    os.replace(temp, path)


def main():
    repo, root, output = sys.argv[1:]
    root = Path(root)
    # A child can outlive its poller briefly during a merger script restart.
    with (root / "pending-index.lock").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise Deferred("another publisher owns the index") from None
        path = root / "pending-index-v1.sqlite"
        try:
            db = open_index(path, repo)
            try:
                api = GitHub(repo, root)
                refresh(db, api, int(time.time()))
                refresh_file_titles(db, api)
                write_rows(db, Path(output))
            finally:
                db.close()
        except sqlite3.DatabaseError as exc:
            if getattr(exc, "sqlite_errorname", "").startswith(("SQLITE_CORRUPT", "SQLITE_NOTADB")):
                # This is a rebuildable cache. Preserve the broken file for diagnosis
                # and let the next index pass start a new complete census.
                path.replace(path.with_suffix(".damaged"))
            raise


if __name__ == "__main__":
    try:
        main()
    except (Deferred, subprocess.TimeoutExpired) as exc:
        print(f"pending index: {exc}", file=sys.stderr)
        sys.exit(75)
    except (KeyError, ValueError, TypeError, OSError, sqlite3.Error, subprocess.SubprocessError) as exc:
        print(f"pending index: {exc}", file=sys.stderr)
        sys.exit(1)
