import OMAReductions.R_oeis_a374645_R1
import Mathlib

/-!
# Step `oeis-a374645.R1.H2.R1`: split off the least admissible `m = 1`

`H2` of that reduction is surjectivity of the sequence onto the positive integers:

    ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

The hypothesis `1 ≤ m` makes `1` the least admissible value. The split is by `m = 1` versus `m ≠ 1`.

**The existential is in the harmless position** (round 728): in the **conclusion**, after the hypothesis, so each branch receives it whole and no
witnesses need combining. Contrast round 729's outermost `∃ M` and round 778's `∃ f` scoping over a biconditional, both trapped.

**The third surjectivity family** — after `a338059` (round 834, withdrawn on collision) and `a367750` (round 836). Three attempts, one collision: that
sits between injectivity (5 attempts, 0 collisions) and `Set.BijOn` (2 attempts, 2 collisions), consistent with round 835's rule that collision risk
tracks the number of valid decompositions. Surjectivity has fewer axes than injectivity — the split must be on the *target value* or on the
existential's structure, not on either of two symmetric variables — which would explain the intermediate rate.

| shape | valid axes | attempts | collisions |
|---|---|---|---|
| injectivity | ≥ 3 (either variable, or a comparison) | 5 | 0 |
| surjectivity | ≥ 2 (target value, or existential structure) | 3 | 1 |
| `Set.BijOn` | 1 | 2 | 2 |

**Completes the sixth injectivity/surjectivity pair** with round 837 (which supplied the injectivity half for this parent). Both halves split at their
least admissible argument `1`.

**Round 833/825's corrected check**: the conclusion is an existential, not an equation, so the forbidden-axis issue does not arise; the axis `m` is a
hypothesis variable and the split does not settle the existential.

Both branches are nonempty (`m = 1` and `m = 2`), so no empty branch.

**Rules checked before writing:** parent wrapped in outer parentheses; `namespace OMA.R_oeis_a374645_R1` with `open OMA.S_oeis_a374645` repeated
(round 621); addressability covered by round 837's test of this parent (round 748). No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of
`1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m` with the existential body's conjunction reproduced.
-/

-- Reduction oeis-a374645.R1.H2.R1 of step oeis-a374645.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a374645_R1_H2_R1

open OMA.S_oeis_a374645

/-- The least admissible `m = 1`. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m = 1 → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- The remaining values `m ≥ 2`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≠ 1 → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 → OMA.R_oeis_a374645_R1.H2 := by
  intro h1 h2 m hm
  by_cases h : m = 1
  · exact h1 m hm h
  · exact h2 m hm h

end OMA.R_oeis_a374645_R1_H2_R1
