# Repair of incidental 403 refusal classification

## Finding and candidate

**The integration blocker is a pre-existing diagnostic-classification bug, reproduced deterministically.** An ordinary Git hook refusal is reported as `policy-refusal` if an incidental object ID or remote path contains `403`. The isolated two-file candidate fixes the classification and preserves actual policy refusals, retry guards and the privacy of remote error text.

PR123's exact head `61233f7ddf2a10fecc5f7369d67ff6249d9f0620` failed in [run 46402057022](https://github.com/tharunekam/open-math-agents/actions/runs/46402057022), [job 141790757506](https://github.com/tharunekam/open-math-agents/actions/runs/46402057022/job/141790757506). Actions checked synthetic merge `80a0aa4af9fe905ccf24d1d35044b4f72313fe99`, combining that head with main `a2e84e16313577c6f3c368337a65aff55477d991`. The failing `refused-group` subcase expected `other-refusal` but received `policy-refusal`. Dependency installation succeeded; the failure stopped the workflow before its later substantive checks.

The independent source-tree binding proves that the failing synthetic merge and the observed main share the exact implementation/test blobs used for this repair. The research-only PR diff does not modify those files. The earlier no-run observation is preserved as historical evidence; it is superseded by this failed exact-head run. Old successful run 46388520459 belongs to a different head and is not validation of PR123.

## Cause

Both `recover_group_transport` and the fallback reason classifier in `tools/git_merge.sh` matched the unrestricted shell pattern `*403*` against the entire captured push output. Git includes the pushed object ID and remote location in refusal diagnostics, so this pattern also matched incidental digits. The deterministic fixture uses `server-403.git`, an ordinary rejecting pre-receive hook and the real local Git writer. With unchanged production code, the focused test fails with exactly the hosted expected/actual reason mismatch.

The original CI assertion did not preserve the full captured push diagnostic, so the precise offending substring in that run cannot be recovered from its public log. The source-level mechanism and its deterministic reproduction are established; a particular random SHA or temporary path in that run is not asserted.

## Two-file fix

`tools/git_merge.sh` now has a shared, silent `group_push_policy_refused` predicate. It recognizes explicit `HTTP 403` status wording, protocol-version forms such as `HTTP/2 403`, Git's `The requested URL returned error: 403` message, and the existing protected-branch and repository-rule messages. Numeric boundaries prevent a `4030` status string from matching. An incidental `403` in an object ID or ordinary remote URL is insufficient.

Transport recovery calls this predicate before considering any recovery attempt. The fallback classifier calls the same predicate while retaining the original precedence of shallow-update and incomplete-pack errors. Existing HTTP429, remote-rejection, unpack and non-fast-forward recovery exclusions remain in place. No writer lock, current-head verification, complete-object guard, push-spacing rule or non-forced publication behavior is removed.

The predicate emits no diagnostic text. The shared `merger_out.txt` entry continues to contain only bounded fixed reason codes; the existing private stderr handling is unchanged.

`tests/test_group_commits.py` preserves the full original matrix as the existing public test, with its body moved to a reusable helper. It adds a focused real-Git refusal fixture whose remote name deliberately contains 403, plus fifteen diagnostic cases covering actual refusal wording, policy text mixed with transport errors, incidental SHA/path digits and nonmatching 4030 strings. The existing full test does not select or skip any of its former cases; the independent reviewer verified that all 41 original case tuples are identical.

## Verification

The focused baseline reproduction reports exactly one failure, the expected `other-refusal` to `policy-refusal` mismatch. The patched candidate passes these exact five unittest methods:

1. `test_refused_group_with_403_remote_path`
2. `test_policy_refusal_diagnostics` — fifteen subcases, including silence of stdout and stderr.
3. `test_chain_and_independent_diff`
4. `test_moved_tip_and_unchanged_shortest_rule`
5. `test_conflicting_paths_or_heads`

Run them from `candidate/` with a writable temporary directory:

```sh
TMPDIR=/path/to/writable/tmp python3 -B -I tests/test_group_commits.py \
  GroupCommitsTest.test_refused_group_with_403_remote_path \
  GroupCommitsTest.test_policy_refusal_diagnostics \
  GroupCommitsTest.test_chain_and_independent_diff \
  GroupCommitsTest.test_moved_tip_and_unchanged_shortest_rule \
  GroupCommitsTest.test_conflicting_paths_or_heads
```

`bash -n tools/git_merge.sh` also passes. A separate owned loopback HTTP server returned 403 to an actual `git ls-remote` invocation. Git emitted `The requested URL returned error: 403`; the candidate recognized that exact captured text as a policy refusal without stdout or stderr. This was a real Git HTTP-transport check, not a remote push or an external repository request.

The first attempt to run the entire original filtered-group matrix encountered the unchanged **4096-MB free-space requirement** with only about 36 MB available, and `bc` is absent locally. That run's additional failures are retained and explicitly classified as environment-limited, not a passing full-suite result. No production guard was overridden. The new focused case uses the ordinary group path and runs within the available environment. The full original matrix and subsequent repository checks remain gates for the next exact-head hosted CI run.

The separate review independently reproduced the one baseline failure, reran the five candidate methods, tested twenty additional predicate cases and twelve production-recovery cases, and checked the shared logger. It found no blocking issue. Its production-function replay uses controlled external-command traces and complements the real local-Git fixture; it is not represented as a complete remote-network run.

## Frozen files and evidence

The candidate is under `candidate/`; its only changed repository paths are:

| Path | SHA-256 |
|---|---|
| `tools/git_merge.sh` | `1c17bb2a6b1dbb5088ec08400434de10cb09c49b9e2d19a15c1ca945035a1c76` |
| `tests/test_group_commits.py` | `d80bb0b4d02ffcb372801fdd5b76d095882e0efade4146e4aa268ce9e3f1f49c` |

`PATCH.diff` has SHA-256 `03b67c0f3608b76681015fa643fb0a95e6d8889ef8c2577413988d88a2a1529d`. `EVIDENCE_MANIFEST.json` binds the baseline identity, patch, original CI failure, focused reproduction, candidate tests and actual HTTP403 check. `independent-review/` holds the separate source-tree and implementation review.

No frozen research evidence, existing cache-fix worktree file or remote ref was edited. Root owns the distinct repair commit, updated PR scope, new exact-head CI and integration.
