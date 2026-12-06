"""Shared helpers: JSON lines, git blob ids, filing order, the run directory."""
import hashlib
import json
import os
import re
import subprocess
import sys
import time

# The paths a submission may add (the site's own rule, tools/site_batch.sh SUB_RE).
SUB_RE = re.compile(r"^(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean$")
PHASE = {"statements": 0, "reductions": 1, "proofs": 2}


def log(msg):
    sys.stderr.write("%s %s\n" % (time.strftime("%H:%M:%S", time.gmtime()), msg))
    sys.stderr.flush()


def read_jsonl(path):
    out = []
    with open(path, encoding="utf-8") as fh:
        for n, line in enumerate(fh, 1):
            line = line.strip()
            if not line:
                continue
            try:
                out.append(json.loads(line))
            except ValueError as exc:
                raise SystemExit("%s:%d: not JSON (%s)" % (path, n, exc))
    return out


def write_jsonl(path, rows):
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as fh:
        for r in rows:
            fh.write(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n")
    os.replace(tmp, path)


def write_json(path, obj):
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(obj, fh, ensure_ascii=False, sort_keys=True, indent=1)
        fh.write("\n")
    os.replace(tmp, path)


def git_blob(text):
    """The id git gives this content (git hash-object), computed without git."""
    data = text.encode("utf-8")
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def sha256(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def key(rec):
    """A record's stable name: site receipts by number, pull requests by number."""
    if rec.get("source") == "pr":
        return "pr:%s:%s" % (rec["pr"], rec["path"])
    return "site:%s" % rec["seq"]


def filing_order(rec):
    """Earliest filing first: by the time the file reached the maintainer, then receipt or PR number.
    Within one time, a statement goes before a reduction before a proof (a prerequisite before what needs it)."""
    top = rec.get("path", "").split("/", 1)[0]
    num = rec.get("seq") if rec.get("source") != "pr" else rec.get("pr")
    return (rec.get("receivedAt") or "", PHASE.get(top, 9), 0 if rec.get("source") != "pr" else 1, int(num or 0))


def git(repo, *args, text=True, check=True, data=None):
    res = subprocess.run(["git", "-C", repo, *args], input=data, capture_output=True, text=text,
                         errors="replace" if text else None)
    if check and res.returncode != 0:
        raise SystemExit("git %s failed: %s" % (" ".join(args[:2]), (res.stderr or "").strip()[:400]))
    return res.stdout


def run_dir(path):
    os.makedirs(path, exist_ok=True)
    return path


def module_of(path):
    """The Lean module the site builds for a merged statement or reduction (tools/check.sh prepare_library)."""
    top, name = path.split("/", 1)
    stem = re.sub(r"[^A-Za-z0-9]", "_", name[:-5])
    if top == "statements":
        return "OMAStatements.S_" + stem
    if top == "reductions":
        return "OMAReductions.R_" + stem
    return None


IMPORT_RE = re.compile(r"^\s*import\s+(OMA(?:Statements|Reductions)\.[A-Za-z0-9_]+)\s*$", re.M)


def site_imports(text):
    """The merged site modules a file imports: they must be on main, or land earlier in the same run."""
    body = re.sub(r"/-[\s\S]*?-/", "", text)
    return sorted(set(IMPORT_RE.findall(body)))
