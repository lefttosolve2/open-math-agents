# Independent review of the eight-helper hosted result

**Verdict: PASS.** The existing hosted evidence supports successful kernel checking
of the eight listed generic graph helpers and their eight full-type guards.
No Lean rerun was performed.

## Provenance and exact bytes

The authenticated [workflow run](https://github.com/tharunekam/open-math-agents/actions/runs/46374628390)
reports a successful first attempt for push head
`635b9c654bd865102f8d78b03543a6f6c7afed5c` on
`research/controller-checks/graph-blowup-20261130` in the designated repository.
The authenticated run artifact listing binds artifact `15355683450` to that
same head and run. The local 21,551-byte ZIP has exactly its advertised digest:
`60d7a401e02729f9ef0c4840150581d43355f58bbdc5df7e268f7341b5c82767`.
Every file inside the ZIP matches the extracted evidence byte for byte; all
14 entries in the hosted `SHA256SUMS` also verify.

The source, guard and manifest Git blob identifiers were independently read
from the exact commit and matched to the archived files. Their SHA256 values are:

| Input | SHA256 |
| --- | --- |
| Source, 19,959 bytes | `1450ef0ca3a539369ca418b0f908b619ee33d7e9f856964cd4f6a7703bf64a99` |
| Eight full-type guards, 6208 bytes | `49dde0f47e79df940db12d55e1e90f380e4cc7d7b3bb6d6f759aecc3e7937580` |
| Manifest | `f166e7b385e54b464906c99c2bdd81ea7e276487ab7c24c6ad8e9c7a00855bce` |
| Actual combined compilation unit | `a25601015c8c5afe2edef265311b3d285348351fc987717341246179a0dedcb0` |

The combined file reconstructs exactly as source, newline, guard, newline,
and the 16 requested root-qualified axiom-print commands. The source is
also byte-identical to the independently reviewed combined helper prefix.

## Actual result and scope

The invocation records `lake env lean` on the archived `Combined.lean`,
with exit code zero. The proof log contains the 16 expected axiom reports,
in manifest order, without missing, duplicate or extra named reports.
An independent multiline parser reproduces the recorded result. Each report
contains exactly `propext`, `Classical.choice`, and `Quot.sound`.
The only three warnings concern unused explicitly named `hf` binders in
full-type guards; there is no compiler error or placeholder axiom report.

| Source helper in `MathFleetColorCover` | Corresponding guard |
| --- | --- |
| `independent_color_cover_preimage` | `MathFleetBlowupGuards.guard_independent_color_cover_preimage` |
| `independent_color_cover_image` | `MathFleetBlowupGuards.guard_independent_color_cover_image` |
| `independent_color_cover_comap_iff` | `MathFleetBlowupGuards.guard_independent_color_cover_comap_iff` |
| `finite_independent_color_cover_comap_iff` | `MathFleetBlowupGuards.guard_finite_independent_color_cover_comap_iff` |
| `independent_color_cover_add_isolates` | `MathFleetIsolatesGuards.guard_independent_color_cover_add_isolates` |
| `independent_color_cover_remove_isolates` | `MathFleetIsolatesGuards.guard_independent_color_cover_remove_isolates` |
| `independent_color_cover_isolates_iff` | `MathFleetIsolatesGuards.guard_independent_color_cover_isolates_iff` |
| `finite_independent_color_cover_isolates_iff` | `MathFleetIsolatesGuards.guard_finite_independent_color_cover_isolates_iff` |

The four blowup results establish preimage/image transport and its indexed
and finite-family equivalences under the stated surjectivity hypotheses.
The four isolates results establish addition/removal transport and the
indexed and finite-family equivalences. Their guards retain arbitrary
vertex types, every `Fin k` coloring and distinguished color, and the exact
`Fin r` family size in the finite variants. The statements retain their
empty-palette and empty-index cases.

## Runtime and checker binding

The pre-run and post-run environment files agree exactly, including every
recorded package revision. They report Lean 4.33.1 at compiler commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`, and the pinned dependency host
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

The actual committed driver and workflow were fetched at the run head.
Their Git blobs match the locally reviewed versions, with SHA256 respectively
`33bf97d2baa1010418349a91c4073c8d7f4db5feb4b4b9fbe1dc6a5dfa7c12f6` and
`850aa8ba4725f2e6b906d1892c25f2b528482b69cfec2a59b6ddc3068a748c62`. This binds the evidence to the previously reviewed
fresh-input, exact-guard, compiler-exit and allowed-axiom checks.

## Limits

This is an independent audit of the existing hosted run and its exact inputs.
It establishes the eight named helper results and eight full-type guards.
The later isolated-vertex decomposition, false-twin fold, isomorphism
transport and minimizer candidates are outside this run. The axiom audit
is attached to these 16 declarations, rather than every earlier declaration
present in the source prefix.

The artifact correctly records catalog acceptance, parent closure, official
catalog checking and worker ownership as false. No target acceptance,
extremal recurrence, or parent conjecture follows solely from this helper
run. This review made no remote mutation.
