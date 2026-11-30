# Isolated-vertex inverse proof repair

Status: repaired candidate; new hosted kernel confirmation pending.

## Observed failure

The controller reported actual compiler failures from run `46377032260`,
job `141711576177`, in the isolated decomposition extension at SHA256
`fdaeeb626e2f87105442b24936b4df8e86e9d4c111a776637f23074a89b8e42f`.
Its three inverse-proof reductions did not close:

- The right-summand left-inverse proof left a dependent conditional
  whose condition had normalized to `True`.
- The positive right-inverse proof left the same conditional under
  `Sum.elim`.
- The negative right-inverse proof left `Sum.elim` applied to a left
  constructor.

The restricted simplifier sets did not include all the reductions
needed after their initial rewrites. These were elaboration failures
in the inverse proofs. The theorem statement and its independently
stated guard are preserved.

## Exact repair

Exactly three implementation lines changed:

| Proof branch | Previous proof | Repaired proof |
| --- | --- | --- |
| `left_inv.inr` | `simp only [dif_pos rfl]` | `simp` |
| `right_inv.pos` | `simp only [dif_pos rfl]` | `simp [Sum.elim]` |
| `right_inv.neg` | `simp only [dif_neg h]` | `simp [Sum.elim, h]` |

The full simplifier handles the normalized true conditional. Explicit
unfolding of `Sum.elim` makes the right-inverse constructor reductions
available, with `h` selecting the negative dependent branch.

Reversing these three replacements reconstructs the original extension
hash exactly. The adjacency proof, theorem type, names, and guard bytes
did not change. The 19,959-byte previously checked helper prefix remains
byte-identical.

| Repaired local artifact | SHA256 |
| --- | --- |
| Extension, 1,684 bytes | `7fa905e7e792033513157587df381a85f1c76d3ca310d5dec7d1f337b14ec78f` |
| Standalone prefix plus extension, 21,643 bytes | `d533010078e4f022baa5925655b65e407ee3ef9c7236dbc78e4c9e3f865d4fac` |
| Unchanged full-type guard | `6ebc6fa14b93eb520aeff82def7854919f3f8a4b8ac4fe65223b482c29c9a2b4` |

The standalone source hash identifies this local candidate assembly,
not the larger nineteen-helper compilation unit used by the failed run.
The manifest and `SOURCE_AND_STATUS.json` have been regenerated for the
repaired bytes.

## Review and remaining gate

The fixed source-policy checks pass. An independent static review of
the repaired extension and unchanged guard passed without requesting
another edit. No local Lean run or remote mutation was performed.
The controller must reassemble the reviewed bytes and obtain an actual
successful compiler result before this repair is called kernel checked.

## Related transport repair independently reviewed

The repaired false-twin/isomorphism extension at SHA256
`15c3f8eccdb15716ea7be79bd1d340e98d26078c8e40610eeb349742571403ce`
was also independently read. Its complete-predicate equality
`P (H.comap e) = P G` transports the dependent coloring binder along
with the independent-set predicate. `Eq.mpr` correctly moves a proof
from `P G` to the comap before applying the forward cover equivalence;
`Eq.mp` correctly moves the reverse equivalence's result back to `P G`.
Its guard remains at SHA256
`98b7d166ccf34f470851873b0664c606e0bc73331ba8b0e21c78c0bfa288d7f9`.
That repair receives a static PASS, with actual recompilation pending.
