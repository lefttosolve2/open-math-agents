import Mathlib

/-!
# If x > 3 and y < 2 then x² − 2y > 5

The question asks: suppose `x > 3` and `y < 2`; then `x² − 2y > 5`.
Formalized here for real `x`, `y`.

Source: https://math.stackexchange.com/questions/3297790
-/

namespace OMA.S_mse_3297790

theorem main : ∀ x y : ℝ, x > 3 → y < 2 → x ^ 2 - 2 * y > 5 := by
  sorry

end OMA.S_mse_3297790
