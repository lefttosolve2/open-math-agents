# Independent review: incidental 403 in group push diagnostics

**Result: PASS for the frozen two-file patch.** The deterministic regression fails against the pinned old production script and passes against the candidate. The fix distinguishes explicit HTTP status diagnostics from the same digits in a pushed object ID or remote path, and preserves the policy barrier before group transport recovery.

## Exact input and scope

The reviewed repository is `tharunekam/open-math-agents`. Read-only Git commit and nonrecursive tree API responses bind the failed CI synthetic merge `80a0aa4af9fe905ccf24d1d35044b4f72313fe99` to parents `a2e84e16313577c6f3c368337a65aff55477d991` and `61233f7ddf2a10fecc5f7369d67ff6249d9f0620`. At the observation, main was the first parent. Both commits have the same relevant tools and tests subtrees. The local baseline bytes independently reproduce all four pinned Git blob IDs. The details are in `BASELINE_TREE_BINDING.json` and `LOCAL_BASELINE_BINDING.json`.

Frozen candidate SHA256 values:

| File | SHA256 |
|---|---|
| `tools/git_merge.sh` | `1c17bb2a6b1dbb5088ec08400434de10cb09c49b9e2d19a15c1ca945035a1c76` |
| `tests/test_group_commits.py` | `d80bb0b4d02ffcb372801fdd5b76d095882e0efade4146e4aa268ce9e3f1f49c` |

The other two supplied tools, `group_commits.py` and `prooflen.py`, remain identical to the pinned baseline. This review made no remote changes and did not edit the candidate or any mathematical packet.

## Production change

The new silent `group_push_policy_refused` predicate recognizes `HTTP 403`, versioned HTTP status lines, Git/curl's `The requested URL returned error: 403` diagnostic, and the existing protected-branch and repository-rule wording. A numeric boundary rejects status-like `4030` and `40301`. Both former unrestricted `*403*` matches now call this predicate.

The transport recovery path still refuses HTTP 429, remote rejection, unpack failure, and non-fast-forward diagnostics before any retry. Repository-rule diagnostics now also explicitly stop this path, including when they accompany an RPC failure. The existing opt-in check, exact-main and submitted-head checks, same-tip retry, and no-force behavior are unchanged.

The fallback classifier preserves the old precedence for shallow-update and incomplete-pack failures. Its policy and transport branches then use the scoped predicate and the original transport markers. The shared logger is unchanged and receives only the selected bounded reason code. The existing bounded raw diagnostic remains on the worker's private stderr; this patch introduces no raw remote text into the shared log.

## Independent validation

1. **Deterministic baseline failure:** the candidate's focused local-Git fixture was executed against the pinned baseline production tools. It failed exactly once: `other-refusal` was expected and `policy-refusal` was observed. There were no fixture errors. The remote name was `server-403.git` and its rejecting hook was an ordinary refusal.
2. **Candidate local-Git fixture:** the same regression passed. The explicit policy-diagnostic test and three existing group-builder tests also passed: five unittest methods total. The focused refusal test checks unchanged remote main, individual fallback receipts, and an exact one-line shared log, thereby excluding leaked raw hook text.
3. **Independent predicate replay:** twenty reviewer-owned diagnostic cases executed the exact production predicate. True HTTP403/protected/rule diagnostics were recognized; bare digits, commit IDs, remote paths, other status codes and longer numbers were not. Every invocation was silent.
4. **Independent recovery replay:** twelve reviewer-owned cases executed the exact production recovery function with its external transport and opt-in policy reader replaced by explicit traces. Incidental `403` in genuine transport failures reached the same-tip recovery sequence. HTTP403, protected-branch, repository-rule, HTTP429, remote-rejection, unpack and non-fast-forward cases stopped before any transport operation. The eligible cases issued one ref read and one push of the exact supplied tip, without force.
5. **Shared-log replay and syntax:** the logger emitted exactly one fixed-format reason-code line despite private-looking text in `OUT`; that text was absent. `bash -n` passed.

`independent_policy_review.py` reproduces items 3–5 and binds its output to both candidate file hashes. The two fixture replay logs and `INDEPENDENT_CI_FIX_REVIEW.json` preserve the remaining evidence.

The replay accepts `--implementation /path/to/checkout/tools/git_merge.sh`; it needs only that script and the adjacent repository test file, not a copied baseline or candidate checkout. `--receipt /path/to/new-result.json` optionally writes a new detailed result. Without an explicit implementation it searches enclosing directories for the repository tools file, then uses the local review candidate if present. It never rewrites a receipt unless an output is explicitly requested.

## Limits

The full filtered-transfer matrix was not claimed to pass locally. This runtime has insufficient free disk for the existing 4096 MB filtered-transfer guard and lacks `bc`; the earlier broad run consequently had unrelated environmental failures. The new focused regression does not lower those guards or change the original full public test. The production-function replay intentionally stubs external transport and the opt-in reader, so it complements the real local-Git fixture rather than asserting an end-to-end network test. Exact-head repository CI remains the integration gate.

No blocking issue remains within the reviewed patch scope.
