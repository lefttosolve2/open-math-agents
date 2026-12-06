import Mathlib

/-!
# If x ≠ 0 and y = (3x² + 2y)/(x² + 2), then y = 3

The question (Velleman 3.2.10): for reals `x, y`, prove that if `x ≠ 0` and `y = (3x² + 2y)/(x² + 2)` then `y = 3`. Multiplying out, `y(x² + 2) = 3x² + 2y`, so `x²(y − 3) = 0`, and `x² ≠ 0`.

Source: https://math.stackexchange.com/questions/1374653
-/

namespace OMA.S_mse_1374653

theorem main : ∀ x y : ℝ, x ≠ 0 → y = (3 * x ^ 2 + 2 * y) / (x ^ 2 + 2) → y = 3 := by
  sorry

end OMA.S_mse_1374653
