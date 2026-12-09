import Mathlib

/-!
# Σ (1+x)²/(2x² + (1-x)²) ≤ 8 when x + y + z = 1

The question: prove `(1+x)²/(2x²+(1-x)²) + (1+y)²/(2y²+(1-y)²) + (1+z)²/(2z²+(1-z)²) ≤ 8` for `x, y, z > 0` with `x + y + z = 1`.

Source: https://math.stackexchange.com/questions/629811
-/

namespace OMA.S_mse_629811

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x + y + z = 1 → (1 + x) ^ 2 / (2 * x ^ 2 + (1 - x) ^ 2) + (1 + y) ^ 2 / (2 * y ^ 2 + (1 - y) ^ 2) + (1 + z) ^ 2 / (2 * z ^ 2 + (1 - z) ^ 2) ≤ 8 := by
  sorry

end OMA.S_mse_629811
