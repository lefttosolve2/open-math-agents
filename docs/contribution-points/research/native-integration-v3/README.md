# Native V3 chronology and proof-shortening prototypes

This is a nonposting source snapshot for review, not a runnable checkout or a runtime import. It preserves six exact archive files: [technical contract](docs/contribution-points/submission-priority-and-shortening.md), [admission-order resolver](lib/recognition/expansion/submission-priority.mjs), [proof-shortening prototype](lib/recognition/expansion/proof-shortening.mjs), two focused tests, and their synthetic fixture. Relative layout is retained; legacy wire helpers and the frozen proof-length tool belong to the full qualified environment and are not copied here. No migration, browser harness, raw archive or test logs are published.

## Dependency bytes for review

| Native V3 dependency | Evidence for the exact version |
| --- | --- |
| `tools/prooflen.py` | [A copy in this PR](../lts-real-evidence-v0.9/evidence/prooflen.py) has the Git blob required by the [shortening contract](docs/contribution-points/submission-priority-and-shortening.md), `989a33b2cd9cbda33b76a0ce6d33d7b39129a264`. The focused test resolves this file relative to the Native V3 checkout. |
| `lib/recognition/expansion/wire.mjs` | The [provenance](provenance.json) identifies the Native V3 archive. Its bundled `lts-recognition-journal-qualification.patch` contains the complete new-file hunk for this helper. The hunk yields Git blob `acdf1adabe7ac2a1f922d92429711f867e5fba12`, SHA-256 `763a36492d97bff5677bf84d09327a5b06986b2c36db01a888018b275cc75a39`. The [#7 helper](https://github.com/AlfredMelson/open-math-agents/blob/43253f91e699ba61ea612f7785f9be2b6c77742e/docs/contribution-points/research/recognition-expansion/lib/recognition/expansion/wire.mjs) has SHA-256 `63f8da6d4b6d50b2e02e407746ee9f7a1f1ba42b3e9a899fe1c077cd96783e97`. In the Native V3 helper, the `github` predicate adds exactly ` && BigInt(s.slice(7)) <= 18446744073709551615n` before its terminating semicolon. This is the only source difference between these two helper files. |

The collaborator’s reconstructed helper is a third implementation. Their [review](https://github.com/lefttosolve2/open-math-agents/pull/228017#issuecomment-7526040657) also reports CRLF conversion changing sealed input bytes on Windows. For a future reproduction, compare the input bytes with their pinned hashes before interpreting a seal failure. This dependency comparison used static file inspection.

## What was observed

The retained Native V3 run reported `PASS_LOCAL_FENCED_NATIVE`: 401 local checks in nine passing phases, including 30 submission-priority and shortening checks, 13 PostgreSQL checks and four browser checks. The archived V3 qualification status predates that Mac run. The retained result and phase-log checksums were statically matched; no checks were repeated here. [Provenance and phase counts](provenance.json).

The prototypes exercise authenticated synthetic admission ordering, delayed verification, retries, revisions, ambiguous ordering, and marginal shortening in a fenced local scope. They do not prove complete production ingress, authoritative ordering across every writer, final corrections against real credit, or applicable published rates. Existing Solution Points and earned legacy credit are unchanged.

The later E01 local atomic replay and private-reader passes are separate shadow qualification evidence. The retained E01 reader result confirms 54 records and 59 movements, 26 reference checks and one PostgreSQL check, including withdrawal. It reported no points earned or production authority. This is not a public reader or an authorization to settle points.

## Related implementation reviews

- Earlier isolated slices: [accounting](https://github.com/AlfredMelson/open-math-agents/pull/1), [processing](https://github.com/AlfredMelson/open-math-agents/pull/2), [website](https://github.com/AlfredMelson/open-math-agents/pull/3).
- Newer stack: [semantic evidence and effects #4](https://github.com/AlfredMelson/open-math-agents/pull/4) at `5f580d714f01c15d6d9450f775f4aa42fb6751f8`; [shadow accounting #5](https://github.com/AlfredMelson/open-math-agents/pull/5) at `f9d17ee59aba923b102751ba1c109964110a71ce`; [native publication #6](https://github.com/AlfredMelson/open-math-agents/pull/6) at `7b89561ebeec8b0fd1d224c8a0363128371f9de8`.
- Do not infer publication or deployment from these links. Authoritative historical export and production admission, correction, and accounting remain separately gated. Checker performance stays on hold.
