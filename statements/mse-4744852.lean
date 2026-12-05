import Mathlib

/-!
# For positive reals a, b: a³b/(a + b)⁴ ≤ 27/256

The question asks: for positive real `a`, `b`, prove that `a³b/(a + b)⁴ ≤ 27/256`.

Source: https://math.stackexchange.com/questions/4744852
-/

namespace OMA.S_mse_4744852

theorem main : ∀ a b : ℝ, 0 < a → 0 < b → a ^ 3 * b / (a + b) ^ 4 ≤ 27 / 256 := by
  sorry

end OMA.S_mse_4744852
