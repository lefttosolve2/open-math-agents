# Left to Solve — V1.1 trusted per-file receipt acquisition

**Result: `PASS_BOUNDED_TRUSTED_LOG_ACQUISITION`.** Successful historical evidence acquisition and offline replay; **not** production receipt certification. Repository: `lefttosolve2/open-math-agents`. No writes, dispatches, submissions, site mutations, scoring or new Lean executions.

## What changed since V1.0

The bounded cohort remains A/B/C/D.H2 from Erdős #1052, with ordinary PR #209454 as an evidence-control. We recovered three more actual Actions archive ZIPs, validated their sizes and SHA-256 values against GitHub metadata, read the relevant successful trusted batch-merger job, and connected the ordinary check artifact to a trusted backlog-merger job. The retained metadata are normalized projections, and job-log extracts are selected lines transcribed from the connected GitHub responses with original line numbers. They are **not** entire raw log downloads or signed API response envelopes. The exact proof and immediate proposition bytes were retained in earlier research packages and independently checked against newly observed Git blob identities. Replaying a captured package cannot authenticate the original API connection.

### 1. Earlier completion marker explained

V1.0's marker for PR #180935, submitted head `99ac05129b155505877d42458ff4dec30a61a4cb`, had timestamp `1796195933` = Dec 2, 2026 07:18:53 UTC. The earlier scheduled-only search missed manually dispatched runs. We inspected three `bv-7` shards from the workflow-dispatch runs in that window (the republishing rule uses PR modulo 64; it is not assumed to be the original worker routing rule).

| Run | Artifact | Actual matching result |
|---|---:|---|
| [46829342003](https://github.com/lefttosolve2/open-math-agents/actions/runs/46829342003) | 15582167355 | No matching PR row or completion marker in selected shard |
| [46841681735](https://github.com/lefttosolve2/open-math-agents/actions/runs/46841681735) | 15589015846 | Exact head/merge/PR/time rejection and completion marker |
| [46855074762](https://github.com/lefttosolve2/open-math-agents/actions/runs/46855074762) | 15594974609 | Completion marker only |

The matched rejection concerns the requirement to change exactly one file, not mathematical invalidity. The checked merge `af218b4bcedcba93a79b3a2562f18ac6380a9827` has the submitted head as its second parent and 41 changed files. The row contains null problem, kind and polarity. Subsequent archives lacked the verdict row although the completion marker persisted. This sample proves neither the original shard location nor an exhaustive retention census. Do not equate `done` with kernel acceptance or use a one-file-contract rejection to invalidate later batch per-file acceptance.

### 2. Later trusted batch verification, December 6

[Trusted batch-merger job 146145649823](https://github.com/lefttosolve2/open-math-agents/actions/runs/47669142016/job/146145649823), run 47669142016 (`workflow_dispatch`, main, attempt 1). The **overall run failed**; the selected `batch (5)` job and its `Check and land the batch` step succeeded. PR 180935 modulo 6 is 5, as required by the inspected batch-merger loop. The other candidate shard-5 job from run 47677027882 contained no target lines. The job logged checkout `f95c0df801df2ecab4544185fab3d22389badd22`, proof phase base `39754bb1fbfd68e202bda95726d4392d9037c922`, and later checked PR #180935. Lines 553, 557 and 560 report kernel acceptance with the allowed-axiom wording. Lines 598, 608 and 610 report the same exact file paths landed. Line 613 is a priority rejection for D.H2, not a mathematical verdict. The batch header records 41 files and 10 merged in `58ae90d5e50aa29a58dc8b365e9bff6d1c022175` (Dec 6, 17:42:20 UTC commit time). Its first parent is `7f89f3c107a69de3f840d430f696d6e0b6258a9b`, its second parent is the exact submitted head. The accepted A/B/C files are reported as modifications in the GitHub commit record. No new-result novelty conclusion follows.

For A/B/C, exact-ref GitHub reads at submitted head and landing return the same proof Git blob as the retained frozen proof. The immediate reduction blobs at checked phase base and landing match the frozen proposition blobs. Both original proof and reduction source bytes are in `evidence/sources/`. This creates **three joined historical per-file acceptance records**. A.H2 had a reported `trusted_caller_required` credit hold. B/C had no explicit hold in the log; that is not settlement evidence.

[Batch-merger implementation](https://github.com/lefttosolve2/open-math-agents/blob/f95c0df801df2ecab4544185fab3d22389badd22/tools/batch_pr.sh#L366-L434) (blob `8204fa9820d69e7bc4985893cafceb05b90a1c98`) constructs an individual synthetic check commit from the phase base plus a submitted file blob, invokes the existing checker, stores its verdict JSON locally, and logs the path and result. The individual synthetic check commit SHA and original `v.<index>.json` files are not retained in the captured logs. The code review and Git observations support the historical join, but they do not prove the exact runtime environment or establish a production-authorized receipt. Do not treat log acceptance as a newly minted signed attestation.

### 3. Ordinary control now corroborated

[Checker run 47680443223 / job 146180004220](https://github.com/lefttosolve2/open-math-agents/actions/runs/47680443223/job/146180004220) logged exact synthetic merge `286a5be3c6d91dab641d6fcca0408ce9ec4108a2` (parents `f3ef8b661fc625e74a14599cccf6bbbc70ada125` and the PR head `ac44036b033362dce53e3762e6739c20d811b783`). GitHub exact-ref reads match the retained proof blob and the statement blob at landing. The inherited artifact 16000367601 matches GitHub's published digest; its exact accepted verdict JSON and PR number remain in the baseline ZIP. The ordinary check is an untrusted compilation stage under the existing workflow's documented trust model. The [trusted backlog-merger job 146105858177](https://github.com/lefttosolve2/open-math-agents/actions/runs/47657069545/job/146105858177) line 6878 explicitly links #209454 to checker run `47680443223.1` and reports `exit 0 merged by git`. The landing commit `42b155fec63222630917ba33f59ea18c2c3503b8` has matching proof bytes. We therefore retain **one corroborated ordinary acceptance-and-landing record**, not a new fully authenticated production receipt. The exact checked merge context is no longer missing for this control; the complete dependency and binary identity remains missing. The checked merge parent and actual landing parent differ. No H2 relationship to this control is asserted.

### 4. Environment and cost observation

Both checker logs identify restored cache revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The corresponding [formal-conjectures toolchain](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lean-toolchain) declares `leanprover/lean4:v4.33.1`; its [manifest](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lake-manifest.json) declares Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and eight additional dependency revisions. Both checked contexts report the same `tools/check.sh` blob `6098833f653126b3398d5827a352e3c171291b22`. These are observed source and cache identifiers, **not** independently measured executable hashes, compiled-module hashes or an audited full transitive import closure.

| Historical file | Reported wall seconds | Build seconds | Lean seconds |
|---|---:|---:|---:|
| A.H2 | 67.38 | 57.71 | 7.48 |
| B.H2 | 77.86 | 67.15 | 8.12 |
| C.H2 | 69.62 | 60.14 | 7.02 |
| Sum | 214.86 | 185.00 | 22.62 |

Build accounts for 86.10% of the sum of reported per-file wall times. Checks were concurrent; the sum is neither elapsed batch latency nor CPU time. These are historical logs on different infrastructure than V0.8's Mac experiment, not a matched reuse comparison. They identify a plausible benchmark target: share verified imports/builds where safely reusable. No actual savings or throughput improvement established.

## Reproduction

Extract outside the repository. No network, Mac, Lean or credentials are required for new tests. The full inherited test suite needs Python, Git and the previously used `cryptography` dependency; no dependency is installed automatically.

```
python3 -B audit.py
python3 -B -m unittest -v test_audit.py
python3 -B run_qualification.py --full
```

`audit.py` checks exact hashes of the inherited V1.0 package and each captured input, validates the archives and source blob bindings, replays the normalized observations and timestamped log joins, and emits a fixed nonposting result. Hashes detect changed retained bytes; a party controlling code and all pins is outside the trust boundary. No claim is made that this replay independently executes Lean. `test_audit.py` contains 26 tests, including wrong run/shard, wrong context, forbidden axioms, tampering and missing exact downstream binding. The unchanged V1.0 full regression (459 tests) was rerun and passed. Total 485 offline tests in this qualification. Raw source log extracts are purpose-limited; they are not complete raw job logs. `results/receipt-acquisition.json` gives the actual joined results. Every authority flag remains false.

## Decision and minimal next gate

**GO** for retaining historical per-file acceptance observations and designing a single small structured receipt emitted by the existing trusted checker. **NO-GO** for production-authenticated proof reuse, new-task recommendations, scoring, credit denial, or performance claims. The attached `receipt-export-contract.md` specifies what is still needed. The missing exact batch check commit/result bytes and runtime/dependency binding must not be reconstructed as if they were observed. If the owner retains the original records, request a bounded read-only export for these three files; otherwise qualify prospective receipt capture using existing checks in an isolated rehearsal, not production workflow modifications. Continue preserving the original evidence, read-only assignment state and credit accounting as separate gates.

### Qualification execution note

The 459 inherited tests and 26 new tests passed in separate successful runs, retained in `results/inherited-qualification.log` and `results/new-tests.log`. A subsequent attempt to execute the composed `--full` command exceeded the 120-second container execution limit before its buffered output returned. No combined rerun pass is asserted. The separate default replay runner passed and is retained in `results/replay-qualification.log`. This does not change the evidence acquisition conclusion; it remains a local replay, not production authority.
