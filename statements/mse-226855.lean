import Mathlib

/-!
# A bounded set of rationals has a supremum

The question asks to show that a bounded set of rational numbers has a supremum.
Formalized here: a nonempty set of rationals that is bounded above has a least upper bound in the reals.

Source: https://math.stackexchange.com/questions/226855
-/

namespace OMA.S_mse_226855

theorem main : ∀ S : Set ℚ, S.Nonempty → BddAbove ((fun q : ℚ => (q : ℝ)) '' S) → ∃ s : ℝ, IsLUB ((fun q : ℚ => (q : ℝ)) '' S) s := by
  sorry

end OMA.S_mse_226855
