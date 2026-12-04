import Mathlib

/-!
# 25ab + 25a + 10b <= 38 when a^2 + b^2 = 1

The question asks: let `a, b > 0` with `a^2 + b^2 = 1`; show that `25ab + 25a + 10b ≤ 38`.
Formalized here for positive reals.

Source: https://math.stackexchange.com/questions/1245070
-/

namespace OMA.S_mse_1245070

theorem main : ∀ a b : ℝ, 0 < a → 0 < b → a ^ 2 + b ^ 2 = 1 → 25 * a * b + 25 * a + 10 * b ≤ 38 := by
  sorry

end OMA.S_mse_1245070
