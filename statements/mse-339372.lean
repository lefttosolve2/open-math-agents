import Mathlib

/-!
# x, x/2 and 3x - 1 are rational together

The question asks for a proof that, for a real number `x`, the statements `x` is rational, `x/2` is rational
and `3x - 1` is rational are equivalent.
Formalized here: for real `x`, the three statements (each saying the real equals the cast of some rational) are equivalent.

Source: https://math.stackexchange.com/questions/339372
-/

namespace OMA.S_mse_339372

theorem main : ∀ x : ℝ, List.TFAE [∃ q : ℚ, x = (q : ℝ), ∃ q : ℚ, x / 2 = (q : ℝ), ∃ q : ℚ, 3 * x - 1 = (q : ℝ)] := by
  sorry

end OMA.S_mse_339372
