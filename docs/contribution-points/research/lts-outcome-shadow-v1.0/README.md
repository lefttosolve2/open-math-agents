# Left to Solve — V1.0 bounded read-only shadow observation

**Qualification status: `PASS_BOUNDED_READ_ONLY_SHADOW_OBSERVATION`.** This qualifies a bounded, nonposting observer and its offline replay, not authenticated production discovery, scoring, or proof reuse. No GitHub writes, workflow dispatches, submissions, site mutations, or Lean executions were performed by this experiment.

## Real evidence collected

Scope selected for this run: the four H2 obligations from the V0.9 cohort, one ordinary checker-artifact control (PR #209454), and the scheduled batch-check shard expected to contain republished verdicts for PR #180935. The other twelve pilot propositions were not refreshed. This is a targeted sample, not a statistical estimate for the platform.

The connected GitHub API reported main at `53babdb805b12c98135965f2d8de40c3dc36b8de` (commit timestamp 2026-12-08 00:26:31 UTC). Exact-ref file reads returned all four H2 proofs and their four reduction files. The three historical proof blobs and all four reduction blobs matched the V0.9 evidence. D.H2 returned proof blob `359dd12008084c88f1be07741d13ccd3968e7c15`. Main advanced to `092444e5e99df84b0aa7958fc1d36f8ff145d39b` (00:33:28 UTC) during collection; a second exact-ref read of D.H2 returned that same blob. This establishes file-presence observations at pinned commits, not the current validity of the proof or of the complete Lean import closure. The known earlier competing PR #163801 was reported open; its changed-file list exactly matched D.H2. Reads are not an atomic transaction across GitHub and the site's assignment system. No current site lease or scoring state is asserted.

* A/B/C/D.H2: `PROOF_FILE_PRESENT_AT_OBSERVED_COMMIT`.
* Other twelve occurrences: `OUTSIDE_FRESH_READ_SCOPE`.
* No new-task recommendations. D.H2's previously tested transfer is retained solely as historical research evidence, with original recorded attribution preserved. The experiment has not measured an actual agent decision, compute saving, or reduction in duplication.

## Existing checker receipts — actual bytes, restricted authority

Two ZIP archives were downloaded through the connected GitHub artifact API. Their archive SHA-256 values match the digests reported by GitHub at collection. The exact bytes are retained under `evidence/`. GitHub API metadata was manually normalized into the bounded projections in `github-observations.json`; these are not raw authenticated response envelopes or signed receipts. Replay verifies the pins and cross-bindings, not the original API connection.

1. **Ordinary control:** [PR #209454](https://github.com/lefttosolve2/open-math-agents/pull/209454), [check run 47680443223](https://github.com/lefttosolve2/open-math-agents/actions/runs/47680443223), artifact 16000367601 (`verdict`). The archive includes an accepted `oeis-a389219` proof verdict and PR number. Its proof bytes, retrieved at the submitted head, reproduce the Git blob observed in the merge commit and at the first new main snapshot. The run/job metadata reports successful checking and upload. The recorded axioms are within the three-axiom allowlist. The statement was observed with the same blob at the first landing parent, landing and new main; the submitted-head statement read returned HTTP 404. This is not treated as proof of absence. The exact checked merge context and trusted downstream verdict stage were not recovered. The [workflow at the landing parent](https://github.com/lefttosolve2/open-math-agents/blob/e03bf428ea4b9c8c810dbe9333ff656e4943f1ff/.github/workflows/check-proof.yml) explicitly distinguishes the untrusted compile stage from a separate trusted stage. Therefore `MATCHED_GITHUB_ARTIFACT_UNTRUSTED_STAGE`, not an authenticated mathematical authorization. No relationship to the H2 cohort is asserted.
2. **H2 batch:** [PR #180935](https://github.com/lefttosolve2/open-math-agents/pull/180935), [scheduled batch-check run 47673617207](https://github.com/lefttosolve2/open-math-agents/actions/runs/47673617207), artifact 16002066201 (`bv-7`, selected by PR modulo 64 for republished verdicts). The archive contains an exact PR/head completion marker in `done.tsv`, but no matching per-file verdict in `verdicts.jsonl`. The one retained verdict belongs to unrelated PR #205592 and is not used. The historical [bot comment](https://github.com/lefttosolve2/open-math-agents/pull/180935#issuecomment-7461850074) reports three accepted H2 files, including one pending credit; D.H2 was rejected because of the earlier PR. The ordinary PR check was skipped. A bounded earlier scheduled-run search did not return an earlier batch-check run for Dec 2; historical acquisition is incomplete. `COMPLETION_MARKER_ONLY_PER_FILE_VERDICTS_MISSING`. A done marker, comment, or another PR's verdict does not authenticate the three proofs.

No production-authenticated checker receipts were admitted. No production equivalence or availability claims are made. No production scoring or point decisions were made.

## Replay / usage

Extract outside the repository. Python 3 and Git are required for inherited offline tests. The full inherited V0.7 signature suite also needs the already-installed `cryptography` package. No new dependency is downloaded, no authentication credentials are required, and no new Lean run is needed.

```sh
python3 shadow.py D.H2
python3 shadow.py --all
python3 shadow.py --all --suppress A.H2
python3 run_qualification.py
python3 run_qualification.py --full
```

The `--suppress` option is a local restrictive overlay, not an authenticated withdrawal feed. Suppressing A.H2 withholds source-derived historical leads across all four H2 targets. The selected target itself can also be suppressed. A missing match, an archive that is no longer live, a changed source, or a stale/unknown assignment cannot authorize a task or a novelty claim. Every output is historical/nonposting regardless of when replayed. The tool does not refresh GitHub; future snapshots require a fresh authorized collection and audit.

`shadow.py` verifies the exact embedded V0.9 ZIP, reconstructs all sixteen historical rows using the V0.9 auditor, checks the pinned observations and archive sizes/hashes/censuses, cross-checks the ordinary proof's recorded identity and verdict, refuses to promote the incomplete batch receipt, and derives the current-snapshot overlay. The fixed sample is intentionally not an arbitrary production receipt importer. Local hashes protect against changed captured inputs; a party controlling both code and pins remains outside this trust boundary. The original source SHA-256 is checked. Current H2 file observations are GitHub-returned blob identities, not an independently recompiled environment.

## Offline qualification

The full regression run executed 56 + 77 + 61 + 59 + 76 + 72 = 401 inherited offline tests, and 58 new shadow tests, all passing. The new tests cover archive size, hash, path and duplicate-member checks, malformed JSON, wrong run/head/PR/merge/statement bindings, forbidden reported axioms, unrelated batch verdicts, missing or changed snapshot records, source suppression, and the actual captured cohort. Mutations of inputs are synthetic negative controls, not additional historical examples. The result is `PASS_BOUNDED_READ_ONLY_SHADOW_OBSERVATION` only. No live performance comparison was executed. Full end-to-end reuse and current target/lease authority are still unqualified. The separate 594-test accounting workstream is not modified.

## Decision and next gate

**GO** for retaining this evidence and developing a narrowly scoped trusted receipt export/adapter. **NO-GO** for enabling production discovery, automated submission, automatic duplicate-credit decisions, or scoring. Before increasing the cohort, obtain trusted per-file checker records for the exact H2 batch heads/artifacts (including checked base/merge context, verifier and toolchain identities, result digest, and accepted publication binding), plus a current authoritative read-only assignment/lease snapshot. Use the existing repository evidence adapter rather than create a separate checker. Only after these inputs can be verified should a representative, isolated asynchronous experiment compare agent research duplication and existing checker throughput with discovery enabled versus disabled. Do not schedule production jobs or add synchronous checker work merely to collect those metrics.

All observations are limited to the captured window. The actual live target status, production receipt authentication, historical points, and resource savings remain unresolved.
