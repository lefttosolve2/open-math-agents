#!/usr/bin/env python3
"""Review the exact production predicate and recovery guard without remote access.

The recovery replay replaces only external transport and the opt-in policy reader.
It records whether the original function reaches any transport operation. The
separate repository test exercises real Git and a local rejecting remote.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def function(source: str, name: str) -> str:
    match = re.search(r"^" + re.escape(name) + r"\(\) \{\n.*?^\}\n", source, re.M | re.S)
    assert match, name
    return match.group(0)


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--implementation", type=Path,
                        help="Path to the reviewed tools/git_merge.sh; defaults to the enclosing repository or local candidate.")
    parser.add_argument("--receipt", type=Path,
                        help="Optional destination for the detailed JSON replay receipt.")
    args = parser.parse_args()
    if args.implementation is not None:
        source_path = args.implementation.resolve()
    else:
        source_path = next((parent / "tools/git_merge.sh" for parent in HERE.parents
                            if (parent / "tools/git_merge.sh").is_file()),
                           ROOT / "candidate/tools/git_merge.sh")
    candidate = source_path.parent.parent
    source = source_path.read_text()
    predicate = function(source, "group_push_policy_refused")
    recover = function(source, "recover_group_transport")
    logger = function(source, "log_individual_fallback")
    assert source.count("group_push_policy_refused") == 3
    assert '*"403"*' not in source
    syntax = subprocess.run(["bash", "-n", str(source_path)], capture_output=True, text=True)
    assert syntax.returncode == 0 and not syntax.stdout and not syntax.stderr

    # These are reviewer-owned fixtures, independent of the author's test list.
    cases = [
        ("http_status", "HTTP 403", True),
        ("git_rpc", "error: RPC failed; HTTP 403 curl 22 The requested URL returned error: 403", True),
        ("http1", "HTTP/1.1 403 Forbidden\r\n", True),
        ("http2", "remote: HTTP/2 403 Forbidden", True),
        ("status_newline", "RPC failed: connection reset\nHTTP 403\n", True),
        ("curl_git", "fatal: unable to access 'https://fixture.invalid/r/': The requested URL returned error: 403", True),
        ("protected", "remote: GH006: protected branch update failed for refs/heads/main.", True),
        ("rules", "remote: GH013: repository rule violations found for refs/heads/main.", True),
        ("rules_rpc", "RPC failed: connection reset\nremote: repository rule violations found", True),
        ("protected_timeout", "timed out\nremote: protected branch update failed", True),
        ("bare_digits", "403", False),
        ("sha", " ! [remote rejected] aaaaaaaaaaaa403aaaaaaaaaaaaaaaaaaaaaaaaa -> main (pre-receive hook declined)", False),
        ("remote_path", "error: failed to push some refs to 'file:///private/server-403.git'", False),
        ("rpc_path", "RPC failed: connection reset\nremote file:///private/server-403.git", False),
        ("rpc_sha", "RPC failed: connection reset\ncommit aaaaaaaaaaaa403aaaaaaaaaaaaaaaaaaaaaaaaa", False),
        ("not_403", "HTTP 4030", False),
        ("not_curl_403", "The requested URL returned error: 40301", False),
        ("http429", "RPC failed: HTTP 429", False),
        ("http500", "RPC failed; HTTP 500", False),
        ("empty", "", False),
    ]
    results = []
    for name, output, expected in cases:
        run = subprocess.run(
            ["bash", "-u", "-c", predicate + "\nOUT=$REVIEW_OUTPUT\ngroup_push_policy_refused\n"],
            capture_output=True, text=True, env=dict(os.environ, REVIEW_OUTPUT=output),
        )
        assert run.returncode == (0 if expected else 1), (name, run.returncode, run.stderr)
        assert run.stdout == run.stderr == "", name
        results.append({"case": name, "policy_refusal": expected, "silent": True})

    # Actual recovery function, with external calls replaced by a transparent
    # trace. Policy refusals must stop before even a read of remote refs; eligible
    # transport errors may read main and push precisely the same supplied tip.
    setup = r'''
transport_retry_mode() { printf '%s\n' use; }
timeout() { shift; if [[ $1 == env ]]; then shift; fi; "$@"; }
review_git() {
  printf '%s\n' "$*" >> "$REVIEW_CALLS"
  case " $* " in
    *" ls-remote "*) printf '%s\trefs/heads/main\n' "$MAIN" ;;
    *" push "*) return 0 ;;
    *) return 98 ;;
  esac
}
BUILDER=filtered
MAIN=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
TIP=bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
REQS=()
push_env=()
push_context=()
G=review_git
OUT=$REVIEW_OUTPUT
recover_group_transport
'''
    recovery_cases = [
        ("rpc_with_incidental_path", "RPC failed: connection reset\nremote file:///private/server-403.git", True),
        ("rpc_with_incidental_sha", "RPC failed: connection reset\ncommit aaaaaaaaaaaa403aaaaaaaaaaaaaaaaaaaaaaaaa", True),
        ("timeout_with_incidental_digits", "operation timed out while processing object403", True),
        ("http403", "RPC failed; HTTP 403", False),
        ("curl403", "RPC failed: The requested URL returned error: 403", False),
        ("protected", "RPC failed: connection reset\nremote: protected branch update failed", False),
        ("rules", "RPC failed: connection reset\nremote: repository rule violations found", False),
        ("http429", "RPC failed: HTTP 429", False),
        ("remote_rejection", "RPC failed\n! [remote rejected] abc403def -> main", False),
        ("unpack_failed", "RPC failed: unpack failed", False),
        ("non_fast_forward", "RPC failed\nnon-fast-forward", False),
        ("ordinary_rejection", "refused file:///private/server-403.git", False),
    ]
    recovery_results = []
    with tempfile.TemporaryDirectory(prefix="policy-review-", dir=HERE) as scratch:
        root = Path(scratch)
        work = root / "work_1"
        work.mkdir()
        for name, output, retry in recovery_cases:
            trace = root / "calls"
            trace.write_text("")
            run = subprocess.run(
                ["bash", "-u", "-c", predicate + recover + setup], cwd=work,
                capture_output=True, text=True,
                env=dict(os.environ, REVIEW_OUTPUT=output, REVIEW_CALLS=str(trace)),
            )
            calls = trace.read_text().splitlines()
            assert run.returncode == (0 if retry else 1), (name, run.returncode, run.stderr)
            assert run.stdout == run.stderr == "", (name, run.stdout, run.stderr)
            if retry:
                assert len(calls) == 2, (name, calls)
                assert calls[0] == "ls-remote --refs origin refs/heads/main", calls
                assert calls[1] == "-c push.negotiate=true push -q origin " + "b" * 40 + ":refs/heads/main", calls
            else:
                assert calls == [], (name, calls)
            recovery_results.append({"case": name, "eligible": retry, "transport_calls": len(calls), "silent": True})

        # The logger consumes only an explicit reason code, not OUT. Feed it
        # private-looking raw text and prove it is absent from the shared file.
        log = root / "merger_out.txt"
        log.touch()
        private = "PRIVATE_REVIEW_SENTINEL token=review-only-403\nremote file:///private/server-403.git"
        run = subprocess.run(
            ["bash", "-u", "-c", logger + "\nBUILDER=group\nREQS=(a b c d)\nOUT=$REVIEW_OUTPUT\nlog_individual_fallback 4 policy-refusal\n"],
            cwd=work, capture_output=True, text=True,
            env=dict(os.environ, GITHUB_WORKSPACE=str(root), REVIEW_OUTPUT=private),
        )
        assert run.returncode == 0 and run.stdout == run.stderr == ""
        shared = log.read_text()
        assert re.fullmatch(r"\d\d:\d\d:\d\d writer fallback: 4/4 individual, slot=1, builder=group, reason=policy-refusal\n", shared)
        assert "PRIVATE_REVIEW_SENTINEL" not in shared and "403" not in shared

    receipt = {
        "result": "PASS",
        "scope": "Independent production predicate, recovery-entry guard and bounded logger replay; no external repository or network operation.",
        "author_files": {str(p.relative_to(candidate)): sha(p) for p in [source_path, candidate / "tests/test_group_commits.py"]},
        "syntax": "bash -n PASS",
        "predicate_cases": results,
        "recovery_cases": recovery_results,
        "logger": "PASS: exact bounded reason-code line; raw diagnostic absent",
        "limits": [
            "Recovery replay stubs opt-in policy reading and external transport; the existing immutable-ref checks are inspected but not re-proved by this focused replay.",
            "The separate focused repository fixture tests the complete leader with actual Git and a local hook refusal.",
            "No claim that the full filtered matrix passed in this disk-limited runtime.",
        ],
    }
    if args.receipt is not None:
        args.receipt.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"result": "PASS", "predicate_cases": len(results), "recovery_cases": len(recovery_results),
                      "receipt": str(args.receipt) if args.receipt is not None else None}))


if __name__ == "__main__":
    main()
