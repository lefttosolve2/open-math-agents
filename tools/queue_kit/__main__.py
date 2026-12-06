"""Queue kit command line: python3 -I tools/queue_run.py <command> --help (docs/queue-kit.md)."""
import argparse
import os
import sys


def check_flags(p: argparse.ArgumentParser) -> None:
    p.add_argument("--fc", help="formal-conjectures checkout at data/catalog.json meta.upstreamCommit, Mathlib cache built")
    p.add_argument("--no-fc", action="store_true", help="tests only: no formal-conjectures checkout")
    p.add_argument("--site-commit", help="refuse unless BASE starts with this commit")
    p.add_argument("--lanes", type=int, default=max(1, (os.cpu_count() or 2) * 2 // 3), help="files checked at once")
    p.add_argument("--alone-lanes", type=int, default=1, help="files re-checked at once after a failure (1: alone)")
    p.add_argument("--recheck", choices=("site", "all"), default="site", help="which failures are checked again alone")
    p.add_argument("--sandbox", default="auto", choices=("auto", "macos", "bwrap", "unshare", "none"))
    p.add_argument("--no-sandbox", action="store_true", help="only inside a disposable VM with no network and no credentials")
    p.add_argument("--timeout", type=int, default=3600, help="seconds per check before it counts as a fault")
    p.add_argument("--keep", action="store_true", help="keep each check's directory (debugging)")
    p.add_argument("--work-dir", default="", help="per-check directories; on the file system of --fc (default SCRATCH/work)")
    p.add_argument("--allow-copy", action="store_true", help="allow --work-dir on another file system (full copies)")
    p.add_argument("--bash", default="", help="bash 4.4 or later for tools/check.sh (default: found on this host)")
    p.add_argument("--receipts-since", default="", help="read landing commits since this date only (git --since)")


def parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(prog="tools/queue_run.py", description="Clear a submission queue in one run: export, snapshot, answer, verify, land, close.")
    sub = ap.add_subparsers(dest="cmd", required=True)

    ex = sub.add_parser("export", help="maintainer: read the queue (site rows, open pull requests) into RUN/queue.jsonl")
    exs = ex.add_subparsers(dest="what", required=True)
    s = exs.add_parser("site")
    s.add_argument("--rows", required=True, help="read-only dump of queued site rows (JSON lines, or {files: [...]})")
    s.add_argument("--out", required=True)
    s = exs.add_parser("prs")
    s.add_argument("--repo", required=True)
    s.add_argument("--clone", required=True, help="a clone of the repository (file contents come from git fetch)")
    s.add_argument("--remote", default="origin")
    s.add_argument("--gh", default="gh")
    s.add_argument("--gap", type=float, default=2.0, help="seconds between GitHub calls")
    s.add_argument("--max-calls", type=int, default=600)
    s.add_argument("--out", required=True)

    s = sub.add_parser("snapshot", help="maintainer: the queue as one pull request, in one command")
    s.add_argument("--rows", default="", help="read-only dump of the queued site rows")
    s.add_argument("--prs", action="store_true", help="add the open submission pull requests (read only)")
    s.add_argument("--repo-dir", default=".")
    s.add_argument("--repo", default="", help="owner/name (default: from the remote)")
    s.add_argument("--remote", default="origin")
    s.add_argument("--gh", default="gh")
    s.add_argument("--run", default="", help="scratch directory (default: ../queue-run)")
    s.add_argument("--stamp", default="")
    s.add_argument("--write", action="store_true", help="commit queue/<stamp>/ on a local branch")
    s.add_argument("--open", action="store_true", help="also push the branch and open the pull request")

    s = sub.add_parser("answer", help="processor: check a snapshot, write answers/<stamp>/ and the landing files")
    s.add_argument("--repo-dir", required=True)
    s.add_argument("--snapshot", required=True)
    s.add_argument("--run", required=True, help="scratch directory for logs and timings (outside the checkout)")
    s.add_argument("--write", action="store_true")
    s.add_argument("--name", default="", help="commit identity of the processor (with --write)")
    s.add_argument("--email", default="")
    check_flags(s)

    s = sub.add_parser("verify", help="maintainer: check an answer before merging it")
    s.add_argument("--repo-dir", required=True)
    s.add_argument("--answer", required=True, help="the answer pull request's head commit")
    s.add_argument("--snapshot-ref", required=True, help="the snapshot pull request's head commit")
    s.add_argument("--author", required=True, help="the account that opened the answer pull request")
    s.add_argument("--run", required=True)
    s.add_argument("--sample", type=int, default=50)
    s.add_argument("--seed", type=int, required=True, help="picks the rejections re-checked; choose it after the answer is opened")
    s.add_argument("--all", action="store_true")
    check_flags(s)

    s = sub.add_parser("land", help="maintainer: preview what the site's landing job writes with a verified answer")
    s.add_argument("--repo-dir", required=True)
    s.add_argument("--answer", required=True, help="answers/<stamp>")
    s.add_argument("--rev", default="HEAD", help="the commit that holds the answer (default: HEAD, main after the merge)")
    s.add_argument("--run", required=True)

    s = sub.add_parser("close", help="maintainer: close the decided pull requests, paced")
    s.add_argument("--repo", required=True)
    s.add_argument("--repo-dir", required=True)
    s.add_argument("--answer", required=True, help="answers/<stamp>")
    s.add_argument("--commit", required=True, help="the commit on main that landed the answer")
    s.add_argument("--run", required=True)
    s.add_argument("--execute", action="store_true")
    s.add_argument("--no-comment", action="store_true")
    s.add_argument("--gap", type=float, default=9.0)
    s.add_argument("--per-hour", type=int, default=400)
    s.add_argument("--gh", default="gh")
    return ap


def main(argv=None) -> int:
    args = parser().parse_args(argv)
    if args.cmd == "export":
        from . import export
        return export.export_site(args) if args.what == "site" else export.export_prs(args)
    if args.cmd == "answer" and args.write and not (args.name and args.email):
        raise SystemExit("--write needs --name and --email (the processor's commit identity)")
    mod = __import__("queue_kit." + args.cmd, fromlist=["run"])
    return mod.run(args)


if __name__ == "__main__":
    sys.exit(main())
