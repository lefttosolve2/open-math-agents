# Contribution Points research archive

[Read the review summary and mandatory chronology requirements](../historical-scoring-review.md).

[Review map: draft stack, local studies and unresolved evidence](../review-map.md).

[Native V3 chronology and proof-shortening source, tests, and retained results](native-integration-v3/README.md) are separate local candidate evidence. The linked implementation drafts remain separate.

[Attribution V2](attribution-v2/README.md) records filing accounts, repository landings, exact-head checker results and explicit acknowledgments between selected submissions. The [findings](attribution-v2/Attribution-v2-findings.md) include the initial blind run and corrected read-only replay. Point amounts, beneficiary shares and historical priority remain open.

The numbered scoring snapshots are [V0.5](lts-scoring-research-v0.5/README.md), [V0.6](lts-calibration-v0.6/README.md), [V0.7](lts-overlap-replay-v0.7/README.md), [V0.8](lts-evidence-admission-v0.8/README.md), and [V0.9](lts-real-evidence-v0.9/README.md). Their original Python source, tests, documentation, selected public/synthetic evidence and prior qualification output are included as text. Supporting historical rulebooks and outcome/receipt snapshots embedded in the same archive are also included. No application, checker, workflow, schema or writer consumes this directory.

## Provenance and review boundaries

- Original input: `lts-real-evidence-v0.9.zip` (3,901,860 bytes), SHA-256 `f7639849b2cb7d70da32b5cf2fb8887f2944f7826d88a764c84979f02304a358`. Its unchanged bytes and nested artifacts are retained privately by the maintainer; request the exact authorized archive if needed. No production exports were provided.
- [Provenance](provenance.json) records original archive paths, hashes, included and excluded files, and which archives had manifests. Entries listed as unlisted were covered by the enclosing archive rather than the package's own manifest. Raw artifact ZIPs without a package manifest were checked for safe entries and ZIP integrity, not treated as source attestations.
- The Git copy is for review, not a byte-identical runnable extraction. No duplicate ZIPs, raw Actions artifact archives, or SQLite databases are committed. The file map lists exclusions with hashes. Proofs are stored as `.lean.txt` with unchanged bytes to keep them visibly separate from submissions. Paths in original manifests and reproduction instructions refer to the unchanged archive, not this review layout. Prior reports are preserved as historical claims, not new results.
- Fixture signing keys and signatures are for tests only. They are never production trust or proof of a real owner's authorization.
- No further tests, Lean executions, production writes, rate adoption or points issuance were performed for this import. The new chronology requirements are a review gate, not implemented or qualified by V0.9.
