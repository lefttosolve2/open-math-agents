import Mathlib

/-!
# 4a^2 + b^2 + 1 >= 2ab + 2a + b

The question asks to prove `4a^2 + b^2 + 1 ≥ 2ab + 2a + b`.
Formalized here for all real `a, b`.

Source: https://math.stackexchange.com/questions/2035680
-/

namespace OMA.S_mse_2035680

theorem main : ∀ a b : ℝ, 2 * a * b + 2 * a + b ≤ 4 * a ^ 2 + b ^ 2 + 1 := by
  sorry

end OMA.S_mse_2035680
