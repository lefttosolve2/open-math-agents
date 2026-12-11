import Mathlib

/-!
# x = −1 iff x³ + x² + x + 1 = 0

The question: prove that `x = −1` if and only if `x³ + x² + x + 1 = 0`, for real `x`. The polynomial factors as `(x + 1)(x² + 1)`, and `x² + 1 > 0`.

Source: https://math.stackexchange.com/questions/2687932
-/

namespace OMA.S_mse_2687932

theorem main : ∀ x : ℝ, x = -1 ↔ x ^ 3 + x ^ 2 + x + 1 = 0 := by
  sorry

end OMA.S_mse_2687932
