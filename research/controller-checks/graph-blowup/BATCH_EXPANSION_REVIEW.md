# Batch expansion review

**Verdict: PASS for the narrow verifier change and exact candidate input binding.**
This is a local static review. The expanded bundle has not been compiled by
this reviewer, and no remote operation was performed.

## Exact verifier delta

The previous driver has SHA256
`33bf97d2baa1010418349a91c4073c8d7f4db5feb4b4b9fbe1dc6a5dfa7c12f6`.
The current driver is byte-for-byte identical after exactly one replacement:

```diff
- require(1 <= len(pairs) <= 12, "unbounded declaration list")
+ require(1 <= len(pairs) <= 32, "unbounded declaration list")
```

The workflow is byte-identical to its previously reviewed and successfully
used version. No other driver byte changed. Consequently the repository,
branch, push-event and checkout binding; fresh evidence-directory check;
committed regular-file and SHA256/Git-blob checks; source policy; exact
root-qualified guard references; unique declaration names; compiler exit
handling; and complete allowed-axiom report checks are unchanged.

The source and guard each retain their 262,144-byte bound. The actual Lean
process retains its 600-second timeout. Workflow permissions, pinned
actions, compiler/dependency pins, cache behavior and shared concurrency
configuration are unchanged.

## Reason for expanding the bound

The current bundle contains 19 source/guard pairs, so a maximum of 12
cannot admit it. A maximum of 32 admits this bundle while retaining an
explicit finite bound of 64 requested axiom reports. Every listed source
and every corresponding guard must still have its own complete acceptable
axiom report; the expanded count does not bypass any per-declaration check.
The existing size and runtime limits remain in force.

## Exact reviewed input

| File | SHA256 |
| --- | --- |
| `verify.py` | `14072b1fb159873ed47582103985921fd781b5a0cbd28062d503fda88c0f5812` |
| `controller-graph-blowup.yml` | `850aa8ba4725f2e6b906d1892c25f2b528482b69cfec2a59b6ddc3068a748c62` |
| `Source.lean` | `e6c7cf97e6cc58f127dc2097c5bce786ee57535031a91f989892184d1b34465b` |
| `Guard.lean` | `6f897d1e2c9135d784c7483ae005fc61c74ae80f881a066d3db3e1feca2d7500` |
| `manifest.json` | `7b4895e2c7f3de929f2c194d12769a005edd7eac71986b47a27cc3290b0156de` |

The source is 38,804 bytes and the guard is 11,982 bytes.
Both SHA256 and Git-blob identities match the manifest. There are exactly
19 pairs and 38 distinct syntactically valid fully qualified names. Each
listed source theorem and guard theorem occurs once, and each guard file
reference binds the exact root-qualified source name. The current fixed
source-policy checks pass for both files.

The first eight declaration pairs, the full 19,959-byte source prefix,
and the prior guard prefix exactly preserve the successful eight-helper
run. The isolated-decomposition append at SHA256
`fdaeeb626e2f87105442b24936b4df8e86e9d4c111a776637f23074a89b8e42f`
and the false-twin/isomorphism append at SHA256
`ed541efccb0c29d93f39cf59d2dcd41802743ad3c7375bd5070e3e31f9e21195`
also occur verbatim in the combined source.

A direct in-memory reconstruction of source, newline, guard, newline,
and the 38 expected root-qualified axiom commands gives SHA256
`a66545200b097edd9f4e226c15e73e4a412a14863f20fb2f742d0a6b8f2e75ec` for 53,951 assembled bytes.
This supplies an independent expected value for the controller's separate
positive preparation check; this review did not repeat that checkout
fixture or the prior 17-test driver suite.

## Scope and remaining gate

The manifest declares nineteen generic helpers, including conditional
normalization of an explicitly minimizing feasible graph/cover pair.
The eleven added helpers remain candidates until the actual hosted Lean
run succeeds for the exact bound inputs and all 38 reports. This narrow
review does not repeat their completed mathematical peer reviews or
claim catalog acceptance, minimum attainment, worker ownership, or parent
conjecture closure. No material issue was found in the reviewed expansion.
