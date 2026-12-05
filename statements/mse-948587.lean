import Mathlib

/-!
# Rationals on both sides of x within epsilon of each other

The question asks to show that for any `ε > 0` there are rationals `q < x < q'` with `|q - q'| < ε`.
Formalized here: for real `x` and `ε > 0`, such rationals `q, q'` exist.

Source: https://math.stackexchange.com/questions/948587
-/

namespace OMA.S_mse_948587

theorem main : ∀ x ε : ℝ, 0 < ε → ∃ q q' : ℚ, (q : ℝ) < x ∧ x < q' ∧ (q' : ℝ) - q < ε := by
  sorry

end OMA.S_mse_948587
