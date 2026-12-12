# Minimal trusted per-file receipt export — proposed, not installed

Goal: reuse the existing trusted checker/merger evidence; no new synchronous Lean compilation or extra scoring authority. Emit one immutable record per exact checked file, with an append-only separate publication observation if it later lands. Attach the raw checker verdict or a durable content-addressed locator. Keep the receipt distinct from score/ownership/lease state.

Required identity and context:

| Field | Meaning |
|---|---|
| repository ID, workflow, run ID, attempt, job ID | Exact trusted issuer execution |
| PR or site receipt ID, submitted head, path, Git blob, SHA-256 | Exact work that was checked |
| phase base and individual synthetic check commit/tree | Exact checker input; not the later landing parent |
| target declaration, polarity, proposition digest | Exact mathematical scope |
| checker revision, configuration, approved axiom policy | Verification contract |
| toolchain, dependency/closure manifest and compiled-environment digest | Exact environment rather than cache-key resemblance |
| verdict, raw result digest, durable raw result locator | Verifiable result; preserve non-mathematical rejection reason |
| check time, source attribution and evidence reference | Historical custody, not award authority |
| separate landing commit, path and blob, accepted publication time | Verified publication observation; never infer from a done marker |

Admission requires an authenticated trusted-source binding for the record bytes (e.g. existing approved workflow provenance and independently checked immutable artifact digest or a separately approved signing/attestation mechanism). Verify exact issuer, attempt, artifact, file, proposition and context; enforce policy and withdrawal. Reject ambiguous, missing, stale, cross-file or mismatched evidence. No automatic scoring/credit denial/task creation. The record carries no point amount. A later source or policy revision cannot silently change the original evidence.

Historical acquisition request: export only the three PR #180935 A/B/C.H2 file records from run 47669142016 job 146145649823, including original synthetic check commit, raw `v.<index>.json` bytes/digest, environment identity and publication binding. The checked phase base and landing are already recovered. Also obtain the ordinary control's exact runtime dependency identity if retained. If unavailable, record the missing fields explicitly; do not generate replacement historical receipts. Start with a bounded prospective local rehearsal of an exporter, using existing successful checker executions and zero additional checker jobs. No secrets or write privileges are requested.
