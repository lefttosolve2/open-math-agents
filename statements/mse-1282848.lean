import Mathlib

/-!
# 4x² + 6xy + 4y² > 0 unless x = y = 0

The question (Spivak, ch. 1, 16 b): show `4x² + 6xy + 4y² > 0` for real `x, y` unless `x = 0` and `y = 0`.

Source: https://math.stackexchange.com/questions/1282848
-/

namespace OMA.S_mse_1282848

theorem main : ∀ x y : ℝ, ¬(x = 0 ∧ y = 0) → 0 < 4 * x ^ 2 + 6 * x * y + 4 * y ^ 2 := by
  sorry

end OMA.S_mse_1282848
