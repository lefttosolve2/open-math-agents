# Left to Solve — Nonposting Verified Mathematical Outcome Registry V0.6

**Decision:** GO for local development and offline qualification only. No production changes, no Codex involvement, no points issued or denied. The word “Verified” names the intended registry; the current local evidence-consistency layer does **not** authenticate kernel execution or certify production equivalence.

## What the real evidence currently supports

Frozen repository `lefttosolve2/open-math-agents`, commit `7b89561ebeec8b0fd1d224c8a0363128371f9de8`. The registry rebuilds all 16 proposition occurrence identities from the exact V0.4 archive and independently checks the six retained Git blobs, proposition source fingerprints and occurrence IDs. Across four branches of Erdős #1052 there are three candidate groups of four propositions each, and four unmatched H4 propositions. No H4 equivalence, inequality, or novelty is asserted.

The included `examples/reported-audit.json` is the actual uploaded audit summary, preserved byte-for-byte (SHA-256 `e7537358d4a34f554a3df0f24077dad80407034d8962ac67a27db4bd54da6f15`). It reports nine successful real comparisons and ten passing controls after reclassification of the single `forbidden_axiom` control, originally 9/10. Its original status was `FAIL_LOCAL_OUTCOME_EQUIVALENCE_REHEARSAL`; its reclassified status was `PASS_LOCAL_EVIDENCE_RECLASSIFIED_ONLY`. This summary is not the raw evidence. The included demonstration SQLite database contains this summary, **zero locally admitted comparison edges**, and zero authenticated relationships. All 16 source occurrences and three candidate groups are reconstructed on read. `results/registry-view.json` is the resulting view, not a certificate. No fake live evidence is installed into the demonstration database.

## One simple workflow

1. Record a proposition occurrence with its exact frozen source and declaration identity. Identical source bodies are comparison hints only.
2. Retain the completed runner's raw bundle and independently reconstruct all 19 expected witness files, check their exact hashes, replay the original parser, and independently reclassify with the corrected parser. Bind both endpoints to the frozen occurrence catalogue and the reported exact environment digest. Store the original result, complete raw file bytes, manifest, and reclassification; don't overwrite history.
3. An admitted raw bundle can expose nine **local consistency-only** direct relationships and three four-member groups in its own environment. The other nine pairwise within-group relationships are inferred connectivity, not direct witnesses. A failed, incomplete, unbound, or unsupported run never adds edges. A reported summary cannot add edges. Withdrawal removes an evidence bundle from the active view, preserves its history, and cannot be undone by replaying the same bytes.

The resulting graph is deliberately narrow: one pinned real cohort, only exact direct definitional-conversion witnesses, no general implication, arbitrary `Iff` or theorem-equivalence search. Even a successfully checked equality of proposition types does not prove a historical proof is available, a contributor authored it, a result is novel, or a proposed award is payable. The index must never mark an unresolved candidate as a duplicate or deny a contributor points because of a missing or timed-out comparison.

### Evidence boundary

| State | Meaning | Automatic action |
|---|---|---|
| `candidate_only` | Same source fingerprint, no admitted local raw evidence | Show candidate declarations |
| `REPORTED_SUMMARY_ONLY` | User supplied a summary of a local audit | Retain report separately; no edges |
| `local_consistency_only` | All raw bytes agree with the exact runner protocol and replayed parser | Show local relationships scoped to that evidence environment |
| `unresolved_no_candidate` | No indexed match in this small corpus | No novelty or distinctness claim |
| Withdrawn | Retained evidence no longer active | Exclude it from current groups, preserve history |

Every output has `earned=false`, `issuance_enabled=false`, `amount_minor=null`, `authenticity_established=false`, `production_equivalence_certified=false`, `independent_kernel_execution=false`, `scoring_authorized=false`, `credit_denial_authorized=false`, and `distinct_value_established=false`. Lookup also has `proof_reuse_authorized=false` and `novelty_established=false`. There is no accounting writer, production network adapter, contributor balance or manual points entry. Withdrawal is administrative local evidence retention, not a scoring decision.

## Run on your Mac — no Codex or Lean required

Extract the ZIP into Downloads. These commands create a separate local SQLite database; the GitHub repository and Lean cache are not touched. Python 3.12+ (standard library only), macOS or Linux.

```bash
cd ~/Downloads/lts-verified-outcome-registry-v0.6
python3 run_registry.py --db registry.sqlite3 import-summary examples/reported-audit.json
python3 run_registry.py --db registry.sqlite3 lookup A.H2
```

This returns the actual candidate declarations, without claiming verified relationships from the summary. To see the complete view:

```bash
python3 run_registry.py --db registry.sqlite3 show
```

**Most useful next action: import the original raw `equivalence-results-*` directory.** No new Lean build is necessary if the full original directory still exists. Supply the actual directory, not its summary JSON. Example (replace the quoted example path with the existing directory; you can drag it from Finder into Terminal):

```bash
python3 run_registry.py --db registry.sqlite3 import-evidence "/path/to/equivalence-results-directory"
```

The adapter supports the original V0.5 run with exactly the `forbidden_axiom` short-name discrepancy (or an original full pass) and a fresh V0.5.1 full pass. It never rewrites the original reported status. The corrected original and fresh-run protocols are distinct environment identities. An import may be blocked by missing files, inconsistent hashes, or this deliberately bounded pilot's size/census limits; do not modify evidence to force it to pass. The raw directory is only read. Additional unrelated files in that directory are ignored; the receipt commits to the exact required evidence file set, including build/stage logs. The script does not unpack untrusted ZIPs or execute any supplied code. If your original directory is unavailable, the V0.5.1 runner is separately retained in `baselines/v051.zip`; it is not invoked here.

An accepted import returns `RETAINED` with `local_relationship_edges: 9`. That is a local consistency result only. If the evidence matches the stored summary, `show` links them by exact result digest, environment and counts. Query `A.H2` again to see the local group. If the original raw run is not admitted, retain the blocker and do not infer missing relationships.

Optional offline test rerun:

```bash
python3 run_qualification.py
```

Expected final status: `PASS_OFFLINE_NONPOSTING_OUTCOME_REGISTRY`, 194 offline checks (56 unchanged V0.4 + 77 unchanged V0.5.1 + 61 new). The new suite uses real SQLite transactions, actual source artifacts, your actual summary and explicitly synthetic full raw bundles to test admission. No real Lean process ran during V0.6 development. The positive raw-bundle branches are tested with synthetic data; your original raw logs have not been independently replayed here.

Local evidence withdrawal, if needed:

```bash
python3 run_registry.py --db registry.sqlite3 withdraw EVIDENCE_ID --reason "Evidence replaced or invalidated"
```

The history is retained. Other independently retained active bundles in the same reported environment remain visible. Exact withdrawn evidence cannot be reactivated by retrying import.

## Implementation and limits

- `frozen.py`: pinned exact V0.5/V0.5.1 parser bytes and archives; independently reconstructs V0.4 occurrence identities from six Git blobs.
- `bundle_audit.py`: read-once bounded raw snapshot, strict JSON, file and context binding, exact witness regeneration, original and corrected classifier replay, full 19-case and control census. Based on the existing V0.5 evidence-audit helper code. Missing/unsafe files, unsupported versions, or ambiguous/malformed evidence fail closed.
- `registry.py`: local SQLite immutable evidence/files/withdrawal tables; atomic import and consistent read snapshot; exact retry idempotency; environment-isolated views; re-audit retained evidence on reads to avoid trusting a saved “passed” boolean. Candidate occurrences are a fixed pinned catalogue rather than a mutable production table. Maximum 16 input bundles/summaries and 24 MiB raw bytes per bundle are local workload bounds, not point caps. No generic caller-supplied edge insertion API.
- `run_registry.py`: local CLI; `run_qualification.py`: checksums and inherited/new offline suites.
- `results/`: real summary-only example DB and exported view, test logs and concise result summary. These are nonposting research evidence, not production credentials.

The SQLite owner is trusted to protect the file: schema checks, immutable triggers and digest verification detect many accidental changes but are not an adversarial security boundary against someone able to rewrite the database and application. A fully fabricated but internally consistent execution bundle can pass the consistency audit. The raw adapter checks reported environment structure and exact retained branch bytes, not independent hermetic attestation of the full dependency closure, checker binaries or actual execution. In particular it cannot prove the true build took place from log files alone. There is no production integration or workload benchmark for this bounded registry; re-auditing each retained bundle on query is an offline design, not a proposal for a synchronous production read path. Crash recovery beyond SQLite's transaction guarantees, independently anchored revocations, cross-worker authority and production scale have not been qualified.

## Next decision

GO for importing the original complete evidence directory, then designing an authenticated typed-expression / exact-proof and relationship receipt adapter with the existing checker. Bind each accepted proof artifact and verdict, proposition identity, dependency/toolchain context, priority and authenticated issuer. Require independent retention and revocation. Keep evidence generation out of the main checker critical path; measure resource contention before any pilot activation. Establish actual proof availability and reuse separately from equivalence. Expand to a diverse held-out cohort only after these gates, and continue treating novelty, mathematical significance, attribution and accounting as distinct decisions. Historical scoring calibration remains outstanding. The separate 594-test accounting baseline has not been changed or rerun by V0.6.
