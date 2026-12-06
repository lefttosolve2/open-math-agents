import Mathlib

/-!
# If (x + √(x² + 1))(y + √(y² + 1)) = 1, then x + y = 0

The question: prove that `(x + √(x² + 1))(y + √(y² + 1)) = 1` implies `x + y = 0`, for real `x, y`. Since `(x + √(x² + 1))(√(x² + 1) − x) = 1`, cancelling gives `y + √(y² + 1) = √(x² + 1) − x`, and symmetrically `x + √(x² + 1) = √(y² + 1) − y`; adding the two gives `x + y = 0`.

Source: https://math.stackexchange.com/questions/1118742
-/

namespace OMA.S_mse_1118742

theorem main : ∀ x y : ℝ, (x + Real.sqrt (x ^ 2 + 1)) * (y + Real.sqrt (y ^ 2 + 1)) = 1 → x + y = 0 := by
  sorry

end OMA.S_mse_1118742
