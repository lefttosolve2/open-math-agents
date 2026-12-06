import Mathlib

/-!
# x − √(x² − x + 1) < 1/2 for every real x

The question: show `x − √(x² − x + 1) < 1/2` for every real `x`. If `x < 1/2` this is clear since the root is nonnegative; otherwise `x² − x + 1 = (x − 1/2)² + 3/4 > (x − 1/2)²`, so `√(x² − x + 1) > x − 1/2`.

Source: https://math.stackexchange.com/questions/2090027
-/

namespace OMA.S_mse_2090027

theorem main : ∀ x : ℝ, x - Real.sqrt (x ^ 2 - x + 1) < 1 / 2 := by
  sorry

end OMA.S_mse_2090027
