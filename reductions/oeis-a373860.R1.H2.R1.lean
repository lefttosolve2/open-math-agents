import OMAReductions.R_oeis_a373860_R1
import Mathlib

/-!
# Step `oeis-a373860.R1.H2.R1`: split the set equality into its two inclusions

`H2` of that reduction identifies the fixed points of the sequence:

    {n | 1 ≤ n ∧ a n = n} = ({1, 2, 3, 4, 16, 32, 124} : Set ℕ)

A set equality splits by `Set.Subset.antisymm` into the two inclusions:

* `H1` — `{n | 1 ≤ n ∧ a n = n} ⊆ {1, 2, 3, 4, 16, 32, 124}`: every positive fixed point is among the seven.
* `H2` — `{1, 2, 3, 4, 16, 32, 124} ⊆ {n | 1 ≤ n ∧ a n = n}`: each of the seven is a positive fixed point.

**Fourth set-equality split**, and the second with an explicit numeral literal:

| round | right-hand side | count |
|---|---|---|
| 954 | `Set.Ici 1` | — |
| 955 | `{k \| IsSemi k}` | — |
| 972 | `{10, 16, 42, 52, 66}` | 5 |
| **976** | **`{1, 2, 3, 4, 16, 32, 124}`** | **7** |

So the numeral-literal form is now confirmed twice, and this one has **seven** entries — the largest explicit set in the lane.

**Seven numerals, with structure worth noting:** `1, 2, 3, 4` are consecutive; then `16, 32` double each other; then `124` breaks the pattern (`32 → 64` would continue it). So the literal is *almost* a doubling sequence but isn't, which makes an "auto-complete the pattern" error plausible — the last entry is the one a reader might silently replace.

> That is a new hazard shape: a set literal with an *almost-regular* pattern, where the irregular final entry is the one most likely to be overwritten by expectation.

**The two inclusions differ in character**, as at round 972: `H1` requires exhausting all `n` (showing no other fixed point exists) and `H2` is seven concrete verifications.

**`1 ≤ n ∧ a n = n`** — a member condition with two conjuncts, the positivity and the fixed-point equation.

**`({…} : Set ℕ)`** — type ascription with the whole literal parenthesised; reproduced.

**`main`** is `intro h1 h2; exact Set.Subset.antisymm h1 h2`.

Both branches substantive.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses. Parent declares `namespace OMA.R_oeis_a373860_R1` with one `open`; repeated (round 621).
Namespace convention verified by the check (round 856). **Occupancy verified per path**; absent from the refreshed 29,256-path set. All seven numerals checked in order against the
parent's text, with particular attention to `124` as the pattern-breaking entry.
-/

-- Reduction oeis-a373860.R1.H2.R1 of step oeis-a373860.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a373860_R1_H2_R1

open OMA.S_oeis_a373860

/-- Every positive fixed point is among the seven listed values. -/
def H1 : Prop := {n | 1 ≤ n ∧ a n = n} ⊆ ({1, 2, 3, 4, 16, 32, 124} : Set ℕ)

/-- Each of the seven listed values is a positive fixed point. -/
def H2 : Prop := ({1, 2, 3, 4, 16, 32, 124} : Set ℕ) ⊆ {n | 1 ≤ n ∧ a n = n}

theorem main : H1 → H2 → OMA.R_oeis_a373860_R1.H2 := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a373860_R1_H2_R1
