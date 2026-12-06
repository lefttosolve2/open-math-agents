"""preprocess: what main already says, read with no compile.

main_state: the files on main at BASE. landed_receipts: the receipts named by the site's own landing commits.
decide: a file that imports a statement or reduction neither on main nor filed earlier in the queue is held; every
other open file goes to gates 3-5 (check.py).
"""
import re

from .common import filing_order, git, key, module_of, site_imports

BOT = " ".join(["github-actions[bot]", "41898282+github-actions[bot]@users.noreply.github.com"] * 2)   # site_batch.sh
LANDING_SUBJECT = re.compile(r"^\[site\] [0-9]+ files \(claim [A-Za-z0-9_-]{1,64}\)$")
RECEIPT = re.compile(r"^Receipt: ([0-9]+) (\S+) (\S+)(?: ([0-9a-f]{64}))?\s*$", re.M)


def main_state(site, rev="HEAD"):
    files = {}
    out = git(site, "ls-tree", "-r", rev, "--", "statements", "reductions", "proofs")
    for line in out.splitlines():
        meta, path = line.split("\t", 1)
        files[path] = meta.split()[2]
    return files


def landed_receipts(site, since, rev="HEAD"):
    """Receipts named by the site's own landing commits on main: one parent, the [site] subject (tools/site_batch.sh)."""
    args = ["log", "--first-parent", "--format=%x1e%P%x1f%an %ae %cn %ce%x1f%s%x1f%B", "-E", "--grep=^Receipt: [0-9]+ "]
    if since:
        args.append("--since=" + since)
    out = git(site, *args, rev)
    seen = {}
    for chunk in out.split("\x1e")[1:]:
        parents, who, subject, body = chunk.split("\x1f", 3)
        if len(parents.split()) != 1 or who != BOT or not LANDING_SUBJECT.match(subject.strip()):
            continue
        for seq, path, handle, entry in RECEIPT.findall(body):
            seen[int(seq)] = (path, handle, entry or "")
    return seen


def decide(recs, on_main):
    """Order, never drop. A file whose statement or reduction is on main, or anywhere in this snapshot (filed before or
    after it), is checked: statements and reductions go first (check.py). A file whose statement is in neither is
    held, "statement pending", and comes back in the next run. Every other open record is "check"."""
    modules = {module_of(p) for p in on_main if p.split("/", 1)[0] in ("statements", "reductions")}
    provided = {module_of(r["path"]) for r in recs if not r.get("pre") and module_of(r.get("path", ""))}
    for r in sorted(recs, key=filing_order):
        r["key"] = key(r)
        if r.get("pre"):
            continue
        missing = [m for m in site_imports(r["content"]) if m not in modules and m not in provided]
        if missing:
            r.update(pre="hold", gate="queue", why="statement pending: %s is not on main or in this snapshot" % ", ".join(missing))
            continue
        r.update(pre="check", why="")
    return recs
