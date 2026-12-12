# Public review copy

The five frozen Python files, the selections, the sealed reference, and all saved decisions have the same bytes as the reviewed package. The first blind prediction remains paired with its original SHA-256 lock. The package was built entirely from public GitHub records and a local research run.

Five JSON input snapshots in this directory omit historical lease UUIDs from public PR descriptions. The text of the acknowledgment, its line number, workflow identifiers, and Git blob and commit IDs are preserved. The file names in the table are relative to the V2 directory. The original prediction lock records the digest of the original blind input. The public-copy digest is provided here so reviewers can distinguish the two versions.

| Input snapshot | Original SHA-256 | Public-copy SHA-256 |
| --- | --- | --- |
| `cases/triangular/provider.json` | `a696af6249e942b1a5dfa6fe27e1fef5605242f2551ab3839c94735c35226d5f` | `89410bb821f1cdf25923d3c3f777692cdef2ea85520b27182e367e1d7a588532` |
| `cases/columns/provider.json` | `b20cf6ca11b8672d5addf590bc75ee51feb7b23adeebcce0808a6e8d26d79cd2` | `15d165e35021f9b8be7fc57b7ed0f6979c1e2fb6d1d8a67fb94dfa1ee47c2116` |
| `cases/blind/provider.json` | `39b910f1ee6646adc578409016665dc2ef6d5c74bc30d020cbdc4493dbfc745e` | `fd25a1d53286db1edc3214f83738d9e7f2c37b9998f841e287c3a53e9ce0956d` |
| `audit/metadata-responses.json` | `4e8bd60cedda95c607ea6aff7acd874a19c16fd21cc8d7923373d30448beea20` | `3a8418882956b2d8b4447f5200a92dcf834dd2a89cd630f128756fa69ded7f1d` |
| `audit/provider-first-import.json` | `e806a01004e7a6fff2fbe521370e58e2e796b700c22d35796f5491c9446564b2` | `fc49567d32fe7cfef12aca59fbcf5f22fcfe96712f105f139ec54579f5946aa2` |

The original ZIP has SHA-256 `36538bfb32a187de291a68e9e0bfa357d762460f93658e520ca05272a316d9b3`. The [first prediction](result-first-import.json), [corrected replay](../cases/blind/result.json), and [independent reference](blind-independent-reference.md) remain available for comparison.
