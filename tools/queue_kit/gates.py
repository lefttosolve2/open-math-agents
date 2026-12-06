"""Gates 1 and 2, as .github/workflows/check-proof.yml runs them, against the snapshot's BASE (no compile).

Gate 1, shape (check-proof.yml, step "Exactly one new file"): the path matches
  ^(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\\.lean$
and the change is a new file, or a new version of a proofs/ file already on main. A site receipt is one file by
construction; its content must match the receipt's git blob (tools/site_batch.sh) and be UTF-8 (tools/lint.py).
Between them, as tools/site_batch.sh does: a receipt that a landing commit on main already names is "landed".
Gate 2, already on main (step "Already on main?"): a statement or reduction on main is rejected; a proof on main is
replaced only when the site's own tools/prooflen.py, run from BASE, prints "shorter".
The rejection reasons are the workflow's own text.
"""
import os
import re
import subprocess
import tempfile
from typing import Dict, List

from .common import git, git_blob

PATH_RE = re.compile(r"^(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean$")
SHAPE_REASON = ("the one change must be a new file proofs/<id>.lean, reductions/<id>.R<n>.lean or statements/<id>.lean "
                "(letters, digits, _ . - only), or a shorter version of a proofs/<id>.lean already on main")


def prooflen(repo: str, base: str, old: str, new: str) -> List[str]:
    """tools/prooflen.py from BASE: 'shorter|not_shorter NEW OLD'."""
    with tempfile.TemporaryDirectory(prefix="queue-kit-len-") as d:
        tool, a, b = (os.path.join(d, n) for n in ("prooflen.py", "old.lean", "new.lean"))
        with open(tool, "w", encoding="utf-8") as fh:
            fh.write(git(repo, "show", "%s:tools/prooflen.py" % base))
        with open(a, "w", encoding="utf-8") as fh:
            fh.write(old)
        with open(b, "w", encoding="utf-8") as fh:
            fh.write(new)
        out = subprocess.run(["python3", "-I", tool, a, b], capture_output=True, text=True).stdout.split()
    return out if len(out) == 3 else ["not_shorter", "?", "?"]


def receipt_landed(r: Dict, receipts: Dict) -> bool:
    """Its receipt is named by a landing commit on main (tools/site_batch.sh, "landed earlier")."""
    got = receipts.get(int(r["seq"])) if r.get("source") == "site" else None
    return bool(got and got[0] == r["path"] and got[1] == r.get("handle")
                and (not got[2] or not r.get("entryHash") or got[2] == r["entryHash"]))


def shape_and_main(recs: List[Dict], repo: str, base: str, on_main: Dict[str, str], receipts: Dict) -> None:
    """Sets pre/gate/why on every record that gate 1 or 2 decides, and on receipts already landed."""
    for r in recs:
        path, content = r.get("path", ""), r.get("content", "")
        r["blob"] = git_blob(content)
        if not PATH_RE.match(path):
            r.update(pre="reject", gate="1", why=SHAPE_REASON)
            continue
        if r.get("notUtf8"):
            r.update(pre="reject", gate="1", why="lint: the file is not UTF-8")
            continue
        if r.get("gitBlob") and r["gitBlob"] != r["blob"]:
            r.update(pre="reject", gate="1", why="the content does not match its receipt")
            continue
        if receipt_landed(r, receipts):
            r.update(pre="landed", gate="queue", why="receipt %s is on main" % r["seq"])
            continue
        if path not in on_main:
            continue
        if not path.startswith("proofs/"):
            r.update(pre="reject", gate="2", why="already on main: %s (someone else's was merged first); take another problem" % path)
            continue
        old = git(repo, "show", "%s:%s" % (base, path))
        res, new_len, old_len = prooflen(repo, base, old, content)
        if res != "shorter":
            r.update(pre="reject", gate="2", why=(
                "already proved: %s is on main. A new proof replaces it only if it is at least 5%% and 20 characters "
                "shorter, comments and spaces not counted (yours: %s, current: %s); otherwise take another problem"
                % (path, new_len, old_len)))
            continue
        r["replaces"] = True
