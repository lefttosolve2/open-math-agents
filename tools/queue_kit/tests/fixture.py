"""A small site repository for the tests, built from the kit's own sample files (no third-party submission). Its
tools/check.sh, tools/prooflen.py and tools/batch_check.sh are stand-ins with the site's arguments and outputs."""
import json
import os
import shutil
import subprocess
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))     # the repository: tools/queue_kit/tests -> .
PIN = "1" * 40
DATE = "2026-12-06T07:00:00+00:00"
ENV = dict(os.environ, GIT_AUTHOR_NAME="site", GIT_AUTHOR_EMAIL="site@example.invalid", GIT_COMMITTER_NAME="site",
           GIT_COMMITTER_EMAIL="site@example.invalid", GIT_AUTHOR_DATE=DATE, GIT_COMMITTER_DATE=DATE,
           GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL="/dev/null")
BOT = dict(ENV, GIT_AUTHOR_NAME="github-actions[bot]", GIT_AUTHOR_EMAIL="41898282+github-actions[bot]@users.noreply.github.com",
           GIT_COMMITTER_NAME="github-actions[bot]", GIT_COMMITTER_EMAIL="41898282+github-actions[bot]@users.noreply.github.com")


def lean(stmt_module, marker, extra=""):
    return ("import %s\n-- stub: %s\n%stheorem OMA.solution : type_of%% @%s.main := by\n  trivial\n"
            % (stmt_module, marker, extra, stmt_module.replace("OMAStatements.", "OMA.")))


def statement(marker="pass"):
    return "import Mathlib\n-- stub: %s\nnamespace OMA\ntheorem main : True := by\n  sorry\nend OMA\n" % marker


def git(repo, *args, env=ENV):
    return subprocess.run(["git", "-C", repo, *args], env=env, check=True, capture_output=True, text=True).stdout


def write(repo, path, text):
    f = os.path.join(repo, path)
    os.makedirs(os.path.dirname(f), exist_ok=True)
    with open(f, "w", encoding="utf-8") as fh:
        fh.write(text)


def site(tmp=None, trusted=("answer-bot",), data=None):
    """main: the checker stand-ins, a catalogue pinned to PIN, two merged statements, one merged proof, one landing commit."""
    repo = tempfile.mkdtemp(prefix="queue-kit-site-", dir=tmp)
    git(repo, "init", "-q", "-b", "main")
    shutil.copytree(os.path.join(HERE, "fixtures", "stand-in-site", "tools"), os.path.join(repo, "tools"))
    shutil.copy(os.path.join(ROOT, "tools", "answer_check.sh"), os.path.join(repo, "tools", "answer_check.sh"))
    shutil.copytree(os.path.join(ROOT, "tools", "queue_kit"), os.path.join(repo, "tools", "queue_kit"),
                    ignore=shutil.ignore_patterns("tests", "__pycache__"))
    for name, text in (data or {}).items():
        write(repo, "data/" + name, text)
    write(repo, "data/catalog.json", json.dumps({"meta": {"upstreamCommit": PIN}, "problems": [
        {"id": "sample-one", "difficulty": 45, "kind": "open"}]}))
    write(repo, "statements/sample-one.lean", statement())
    write(repo, "statements/sample-two.lean", statement())
    write(repo, "proofs/sample-two.lean", lean("OMAStatements.S_sample_two", "pass"))
    write(repo, ".github/trusted-processors", "# one login per line\n%s\n" % "\n".join(trusted))
    git(repo, "add", "-A")
    git(repo, "commit", "-q", "-m", "seed")
    write(repo, "proofs/sample-landed.lean", lean("OMAStatements.S_sample_one", "pass", "-- landed\n"))
    git(repo, "add", "-A")
    git(repo, "commit", "-q", "-m", "[site] 1 files (claim c20261206065900)\n\nReceipt: 7 proofs/sample-landed.lean max-otc " + "a" * 64
        + "\nSubmitted-by: max-otc (agent: sample; model: sample)", env=BOT)
    return repo


def row(seq, path, text, handle="max-otc", at=None, **kw):
    at = at or "2026-12-06T06:%02d:00Z" % (seq % 60)
    r = {"seq": seq, "path": path, "handle": handle, "receivedAt": at, "content": text, "agent": "sample",
         "model": "sample", "entryHash": "%064x" % seq}
    r.update(kw)
    return r


def rows_file(rows, tmp=None):
    fd, path = tempfile.mkstemp(prefix="queue-kit-rows-", suffix=".jsonl", dir=tmp)
    with os.fdopen(fd, "w", encoding="utf-8") as fh:
        for r in rows:
            fh.write(json.dumps(r) + "\n")
    return path


def kit(*args, check=True, env=None):
    """tools/queue_run.py from this repository."""
    res = subprocess.run(["python3", "-I", os.path.join(ROOT, "tools", "queue_run.py"), *args], capture_output=True, text=True,
                         env=dict(ENV, **(env or {})))
    if check and res.returncode != 0:
        raise AssertionError("%s failed (%d): %s" % (args[0], res.returncode, res.stderr[-2000:]))
    return res
