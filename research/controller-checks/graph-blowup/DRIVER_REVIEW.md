# Independent review of the fixed graph-helper checker

**Verdict: PASS for the reviewed fixed-purpose driver and workflow.** No unresolved material finding remains in the reviewed driver bytes. This is a static and focused local-input review, not a Lean kernel verdict.

## Exact reviewed identities

| File | SHA256 |
|---|---|
| `verify.py` | `33bf97d2baa1010418349a91c4073c8d7f4db5feb4b4b9fbe1dc6a5dfa7c12f6` |
| `controller-graph-blowup.yml` | `850aa8ba4725f2e6b906d1892c25f2b528482b69cfec2a59b6ddc3068a748c62` |
| Four-helper `Source.lean` | `0c84767f7bcbf9545ec89d5ff7f96fb7ccb1cc1ac167185104317946583ea2ba` |
| Four-helper `Guard.lean` | `0b2962db5fe7f37e14bd8116496c5bd068d95faa8db99a1e1526b36965e8727c` |
| Four-helper `manifest.json` | `679faf743196e276916806da82b46e0cf1e544d4265ab882fa278fb126bede13` |

The controller subsequently proposed batching eight helpers. The driver review applies to the unchanged driver above; the final combined payload needs its own recorded hashes and semantic review. The local end-to-end fixture used the four-helper snapshot listed here.

## Concrete findings and fixes

Three demonstrated issues were corrected by the controller and then rechecked:

1. **Axiom report boundaries.** The initial regex accepted report-shaped substrings. The final parser matches complete lines. Embedded warning text and trailing garbage are rejected; missing, duplicate, extra and forbidden-axiom reports also fail.
2. **Exact guard references.** A raw substring could match a string literal or a longer identifier. For this fixed bundle, strings are forbidden and the root-qualified declaration name must have exact identifier boundaries.
3. **Comment stripping.** The initial stripper could hide an initializer between comment markers inside strings, or turn `import/- separator -/SomeUnpinnedModule` into a token that escaped the import whitelist. The fixed checker rejects raw double quotes and preserves whitespace/newlines while removing comments. Both reproductions now fail.

The fresh-evidence-directory requirement also makes a reused prior result an explicit preparation failure.

## Input and guard binding

The driver checks the repository, push event, exact branch and event/checkout HEAD. It rejects tracked checkout modifications. Source and guard must be committed, regular mode-`100644` inputs matching their Git blob and SHA256. The exact assembled bytes are preserved and checked before and after compilation.

The reviewed four guards each spell out the full theorem parameters, independence assumptions and color-cover quantifiers, then directly ascribe that type to the root-qualified source declaration. No inferred `type_of` shortcut is used. All source theorem names and all separate guard theorem names are included in the appended axiom audit.

The driver mechanically binds the actual source/guard bytes and event commit. It does not fetch or attest historical `source_provenance` fields in the manifest; any claim that an earlier file is preserved as a byte prefix is a separate provenance review.

## Failure handling, pins and workflow

A nonzero compiler exit, timeout, bad report, forbidden axiom, changed assembled source or failed post-check environment validation prevents a `kernel_checked` result. Timeouts terminate the process group with a kill fallback. Finalization without a completed check writes `not_verified`; the workflow's last gate accepts only `kernel_checked`. Earlier workflow failures remain failures despite always-run evidence steps.

The runtime checks formal-conjectures, the Lean toolchain and compiler commit, Mathlib and all package checkout revisions. It rejects tracked dependency changes and repeats identity checks after compilation. Only the exact trusted cache key is restored; this workflow saves no cache.

The workflow has `contents: read`, does not persist checkout credentials and contains no repository-ref, worker-state or lease mutation. Its `math-fleet-verify` concurrency group deliberately shares serialization with other workflows using that group. With `cancel-in-progress: false` and `queue: max`, it does not cancel active work.

## Focused local validation

All **17 focused checks passed**. A fresh local Git fixture containing the actual four-helper source, guards and manifest passed full `prepare()`; the resulting assembled bytes and eight expected report names matched exactly.

Negative checks covered source-hash mismatch, event-HEAD mismatch, executable input, reused evidence directory, missing/extra/duplicate reports, `sorryAx`, report-shaped diagnostic fragments, the comment/string and extra-import reproductions, and a guard-name prefix collision. Finalizing without a check produced `not_verified`.

The actual machine-readable test evidence is `DRIVER_TEST_RESULTS.json`. No Lean process was executed during this driver review and no remote mutation was performed.

This remains a fixed reviewed-input checker, not a complete Lean lexer or a general hostile-code sandbox. Actual hosted execution and the resulting exact-hash compiler evidence are still required before describing any helper as kernel checked.
