# Contribution Points evidence and scoring review

This first review slice adds offline repository evidence and versioned scoring code. It can replay accepted verification receipts, classify scoped mathematical transfer and proof improvements, and calculate hypothetical amounts when the pinned rules accept independently attested facts. No application route calls these modules. The existing native app, Solution Points, proof work and deployment configuration stay on their current paths.

The proposed release scope is for team approval. It excludes the frozen candidate's synthetic native integration, history intake, deferred worker activation, and PostgreSQL publication and accounting proposals. Those belong in independently reviewed changes after their authority, data model and qualification gaps are closed. The frozen candidate `c5c1fc280` and its test evidence are retained separately.

| Code | Scope |
| --- | --- |
| [Repository evidence](../../lib/recognition/implementation/repository-evidence.mjs) | Accepts independently pinned provider projections and local Git objects. Keeps source role, exact publication, verdict, and unresolved evidence separate. Reads local Git with networking disabled. |
| [E02 evaluator](../../lib/recognition/automated/evaluate.mjs) | Requires signed matched CPU facts, a comparable released baseline, and independently bound beneficiary ownership. Evaluates all three repeats conservatively and conserves joint allocations in integer hundredths. The canonical signing wire is bounded before hashing. |
| [Registered-blocker C07 evaluator](../../lib/recognition/remediation/strategy.mjs) | Runs a separate synthetic rule under the pinned 1.4 candidate. The rule has no authority to award for the real A282504 case. |
| [Transfer classifier](../../lib/recognition/implementation/transfer.mjs) and [E01 classifier](../../lib/recognition/implementation/e01.mjs) | Accept custody-validated internal facts. Group overlapping transfer or improvement evidence and hold valuation. The adapters and type checks do not prove global originality, independent authorship, canonical entitlement or effective accounting. |

All example signers and beneficiary records in the test fixtures are synthetic. A digest identifies retained bytes. Authenticity also requires independent custody and trust configuration. The pure classifiers accept internal fact objects, and these APIs are not public ingestion endpoints. No stage can issue actual points from these modules.

## Verify from a clean checkout

Use Node.js 22.23 or later and Git. The tests need no package install, database, network or retained external archive. They construct disposable Git and cryptographic fixtures and do not run Lean.

```sh
node --test tests/recognition-automated.test.mjs \
  tests/recognition-implementation-*.test.mjs \
  tests/recognition-remediation-strategy.test.mjs
```

The exact old A282504 and shortest-proof source replays remain in the sealed candidate with their independently pinned archives. Tests in this branch exercise the same classifiers and evaluator without bringing large provider receipts into the repository. The native site in this branch has no enabled recognition state. Its exact checkout can be verified using the repository's [local application commands](../../README.md#setup) and disposable catalogue/Desk fixtures. Use [the Points Guide](points-guide.md) for the public-language policy under review.

## Proposed review sequence

1. Review the evidence and scoring modules here, including the trust boundary and non-issuing outcomes. Agree the limited scope.
2. Review native read-model integration and incremental publication independently, using real catalogue and recognition records in an isolated environment, with consistent complete cuts and verified cache withdrawal. The prior fixture frontend and database gate establish neither production source coverage nor this integration.
3. Review any capture worker only after proving observable capacity and the unchanged foreground margin. Review the already sealed rate-free historical pilot under a separate grant. Review the writer as its own change after effective cross-writer exclusivity, immutable authority and correction contracts are verified.

[AC-01–AC-12 review register](acceptance.md)
