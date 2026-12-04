import Mathlib

/-!
# Solving sqrt(9 - x^2) > x^2 + 1

The question asks to solve `sqrt(9 - x^2) > x^2 + 1` exactly.
Formalized here: for real `x`, the inequality holds iff `x^2 < (-3 + sqrt 41) / 2`.

Source: https://math.stackexchange.com/questions/3797646
-/

namespace OMA.S_mse_3797646

theorem main : ∀ x : ℝ, x ^ 2 + 1 < Real.sqrt (9 - x ^ 2) ↔ x ^ 2 < (-3 + Real.sqrt 41) / 2 := by
  sorry

end OMA.S_mse_3797646
