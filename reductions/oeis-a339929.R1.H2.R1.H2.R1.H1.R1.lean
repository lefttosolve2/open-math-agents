import OMAReductions.R_oeis_a339929_R1_H2_R1_H2_R1
import Mathlib

/-!
# Step `oeis-a339929…H2.R1.H2.R1.H1.R1`: split the two doubling inequalities

`H1` of that reduction is a two-sided growth bound: past some threshold `B`, consecutive values of `a` differ by at
most a factor of `2` in either direction:

    ∃ B : ℕ, ∀ n, B ≤ a n → B ≤ a (n + 1) →  a (n+1) ≤ 2 * a n  ∧  a n ≤ 2 * a (n+1)

The conclusion is a **conjunction of two inequalities**, so it splits into the two directions:

* `H1` — the **upward** bound `a (n+1) ≤ 2 * a n`;
* `H2` — the **downward** bound `a n ≤ 2 * a (n+1)`.

They are independent: one bounds the growth of the sequence from below, the other from above, and a sequence can
violate either alone. `main` conjoins them.

**Glue note.** The split combines an existential constant (`∃ B`), which is sound here by round 594's refinement: the
constant appears in the hypotheses as a **lower** bound (`B ≤ a n`), so increasing `B` makes those hypotheses
*stronger*. Hence `B = max B₁ B₂` satisfies both branches' hypotheses whenever it satisfies either, and one threshold
serves both. The polarity of the monotonicity is what makes this work — the same shape with a smaller-is-stronger
hypothesis would not.
-/

-- Reduction oeis-a339929.R1.H2.R1.H2.R1.H1.R1 of step oeis-a339929.R1.H2.R1.H2.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a339929_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a339929

/-- The upward doubling bound. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, B ≤ a n → B ≤ a (n + 1) → 1 * a (n + 1) ≤ (1 + 1) * a n

/-- The downward doubling bound. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, B ≤ a n → B ≤ a (n + 1) → 1 * a n ≤ (1 + 1) * a (n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a339929_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨B1, hB1⟩ := h1
  obtain ⟨B2, hB2⟩ := h2
  refine ⟨max B1 B2, fun n hn1 hn2 => ?_⟩
  exact ⟨hB1 n (le_trans (le_max_left _ _) hn1) (le_trans (le_max_left _ _) hn2),
         hB2 n (le_trans (le_max_right _ _) hn1) (le_trans (le_max_right _ _) hn2)⟩

end OMA.R_oeis_a339929_R1_H2_R1_H2_R1_H1_R1
