import Mathlib

/-!
# x + y = 1, x, y ≥ 0 gives √(x²+1) + √(y²+1) ≥ √5

The question: for nonnegative reals `x, y` with `x + y = 1`, show `√(x² + 1) + √(y² + 1) ≥ √5`.

Source: https://math.stackexchange.com/questions/467183
-/

namespace OMA.S_mse_467183

theorem main : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y = 1 → Real.sqrt 5 ≤ Real.sqrt (x ^ 2 + 1) + Real.sqrt (y ^ 2 + 1) := by
  sorry

end OMA.S_mse_467183
