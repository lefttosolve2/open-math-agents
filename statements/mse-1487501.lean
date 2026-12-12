import Mathlib

/-!
# 5x^2 - 4xy + 6y^2 ≥ 0

The question asks how to prove `5x^2 - 4xy + 6y^2 ≥ 0` for real `x, y`.
Formalized here: the inequality for all real `x, y`.

Source: https://math.stackexchange.com/questions/1487501
-/

namespace OMA.S_mse_1487501

theorem main : ∀ x y : ℝ, 0 ≤ 5 * x ^ 2 - 4 * x * y + 6 * y ^ 2 := by
  sorry

end OMA.S_mse_1487501
