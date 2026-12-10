import OMAReductions.R_mo_491563_R1
import Mathlib

/-!
# Step `mo-491563.R1.H1.R1`: split off the least admissible `n = 2`

`H1` of that reduction asserts that central trinomial coefficients are never perfect powers:

    ∀ n b e : ℕ, 1 < n → 1 < e → centralTrinomial n ≠ b ^ e

Two hypotheses carry legible bounds, on **different** variables:

| hypothesis | variable | least element |
|---|---|---|
| `1 < n` | `n` | **`2`** |
| `1 < e` | `e` | `2` |

The split is on `n` at its least admissible value `2`, giving `n = 2` versus `n ≠ 2`.

**Why `n` and not `e`.** Both are equally legible, so the choice is made on **which one the conclusion is about**: the conclusion is `centralTrinomial n ≠ b ^ e`, which
mentions `n` as the *argument of the central function* and `e` as the *exponent*. Splitting on `n` isolates the base case of the family of coefficients; splitting on
`e` would isolate the exponent `2`, giving a "not a perfect square" branch — a different and arguably narrower claim.

That is a new selection criterion: when two variables have equally legible bounds, choose the one **whose least case is more informative for the conclusion**. Round
866 used a similar idea (independence), round 872 (parity adjustment); this is a third ground for choosing among ties.

**`1 < e` gives least `2`, so `b ^ e` starts at `b ^ 2`** — the branch `n = 2` still ranges over all `b` and all `e ≥ 2`, because only `n` is being split. So the split
isolates one coefficient, not one case of the power.

**Round 869's check passes**: the conclusion is a disequality `centralTrinomial n ≠ b ^ e`, not an equality to the bound value — so the disjuncts/values are not
unreachable.

**Round 856's "availability is not desirability"**: a split on `e` would also be sound; the reasoning above is about which is better, not which is legal.

**`open scoped BigOperators` repeated** though the statement uses no `∑` or `∏` notation — the parent carries it and round 779's rule says repeat the parent's opens
regardless.

Both branches are nonempty (`n = 2` and `n = 3`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_mo_491563_R1` with **two** opens (`OMA.S_mo_491563` and `scoped BigOperators`); both repeated
(round 621). Namespace convention verified by the check (round 856). **Occupancy checked** with round 871's instrument: `mo-491563.R1.H1.R1` is absent from the
28,644-path occupied set. No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of the two-hypothesis chain.
-/

-- Reduction mo-491563.R1.H1.R1 of step mo-491563.R1.H1
-- Credit: @thread3d

namespace OMA.R_mo_491563_R1_H1_R1

open OMA.S_mo_491563
open scoped BigOperators

/-- The least admissible `n = 2`. -/
def H1 : Prop :=
  ∀ n b e : ℕ, 1 < n → 1 < e → n = 2 → centralTrinomial n ≠ b ^ e

/-- The remaining range `n ≠ 2`. -/
def H2 : Prop :=
  ∀ n b e : ℕ, 1 < n → 1 < e → n ≠ 2 → centralTrinomial n ≠ b ^ e

theorem main : H1 → H2 → OMA.R_mo_491563_R1.H1 := by
  intro h1 h2 n b e hn he
  by_cases h : n = 2
  · exact h1 n b e hn he h
  · exact h2 n b e hn he h

end OMA.R_mo_491563_R1_H1_R1
