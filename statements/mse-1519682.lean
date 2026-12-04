import Mathlib

/-!
# √(x-1) + √(y-1) ≤ √(xy)

The question asks to show `√(x-1) + √(y-1) ≤ √(xy)`. Formalized for real `x, y ≥ 1`, where both square roots on the left are of nonnegative numbers.

Source: https://math.stackexchange.com/questions/1519682
-/

namespace OMA.S_mse_1519682

theorem main : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → Real.sqrt (x - 1) + Real.sqrt (y - 1) ≤ Real.sqrt (x * y) := by
  sorry

end OMA.S_mse_1519682
