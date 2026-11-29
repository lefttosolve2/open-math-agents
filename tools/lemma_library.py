"""Local index of Lean-audited declarations from a checkout of Left to Solve."""
import argparse
import json
from pathlib import Path
import sqlite3
import subprocess
import sys
import tempfile
from urllib.parse import quote


ROOT = Path(__file__).resolve().parents[1]
STORE = ROOT / ".oma" / "lemma-library.sqlite3"
REPO = "https://github.com/lefttosolve2/open-math-agents"


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def index(db, files):
    revision = git("rev-parse", "HEAD")
    # The checker prepares imports from the working tree, including untracked reductions.
    dirty = git("status", "--porcelain", "--untracked-files=all", "--", "reductions", "statements")
    if dirty:
        raise ValueError("index from a clean checkout of the merged reductions and statements")
    for file in files:
        path = Path(file)
        if path.parent not in (Path("proofs"), Path("reductions")) or path.suffix != ".lean":
            raise ValueError(f"expected proofs/<id>.lean or reductions/<id>.lean, got {file}")
        source = path.as_posix()
        blob = git("rev-parse", f"{revision}:{source}")
        if blob != git("hash-object", "--", source):
            raise ValueError(f"{source} differs from the committed source")
        # Link to the source change, even when this tool is run from a local feature branch.
        source_revision = git("log", "-1", "--format=%H", revision, "--", source)
        with tempfile.TemporaryDirectory() as directory:
            verdict = Path(directory) / "verdict.json"
            report = Path(directory) / "declarations.json"
            check = subprocess.run(["bash", "tools/check.sh", source, verdict, report], cwd=ROOT)
            result = json.loads(verdict.read_text()) if verdict.exists() else {}
            if check.returncode or result.get("verdict") != "accepted":
                raise ValueError(f"{source}: {result.get('reason', 'checker failed')}\n{result.get('log', '')}")
            rows = json.loads(report.read_text())
        if git("hash-object", "--", source) != blob:
            raise ValueError(f"{source} changed while Lean was checking it")
        # Publish only after the file and individual declarations have passed.
        with db:
            db.execute("DELETE FROM lemmas WHERE source = ?", (source,))
            db.executemany(
                "INSERT INTO lemmas(name, statement, source, revision, line, axioms, dependencies) "
                "VALUES (?, ?, ?, ?, ?, ?, ?)",
                [(r["name"], r["statement"], source, source_revision, r["line"],
                  json.dumps(r["axioms"]), json.dumps(r["directTheorems"])) for r in rows],
            )
        print(f"{source}: indexed {len(rows)} declarations", file=sys.stderr)


def search(db, terms, limit):
    # Quote each literal for FTS5, including punctuation and words like AND.
    query = " AND ".join('"' + word.replace('"', '""') + '"' for term in terms for word in term.split())
    if not query or limit < 1:
        raise ValueError("provide search terms and a positive result limit")
    for name, statement, source, revision, line, axioms, deps in db.execute(
        "SELECT name, statement, source, revision, line, axioms, dependencies FROM lemmas "
        "WHERE lemmas MATCH ? ORDER BY rank, source, name LIMIT ?", (query, limit)
    ):
        print(json.dumps({
            "name": name, "statement": statement, "source": source, "revision": revision,
            "url": f"{REPO}/blob/{revision}/{quote(source)}#L{line}",
            "axioms": json.loads(axioms), "directTheorems": json.loads(deps),
        }, ensure_ascii=False))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    ingest = commands.add_parser("index", help="check committed proof or reduction files and index their theorems")
    ingest.add_argument("files", nargs="+")
    lookup = commands.add_parser("search", help="search indexed names and statements, printing JSON Lines")
    lookup.add_argument("terms", nargs="+")
    lookup.add_argument("--limit", type=int, default=20)
    args = parser.parse_args()
    if args.command == "search" and not STORE.exists():
        parser.exit(1, "No lemma library yet. Run tools/oma.sh library index <file> first.\n")
    STORE.parent.mkdir(exist_ok=True)
    try:
        with sqlite3.connect(STORE, timeout=30) as db:
            db.execute(
                "CREATE VIRTUAL TABLE IF NOT EXISTS lemmas USING fts5("
                "name, statement, source UNINDEXED, revision UNINDEXED, line UNINDEXED, "
                "axioms UNINDEXED, dependencies UNINDEXED)"
            )
            if args.command == "index":
                index(db, args.files)
            else:
                search(db, args.terms, args.limit)
    except (OSError, ValueError, subprocess.CalledProcessError, sqlite3.Error) as error:
        parser.exit(1, f"lemma library: {error}\n")


if __name__ == "__main__":
    main()
