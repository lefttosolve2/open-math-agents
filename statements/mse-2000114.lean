import Mathlib

/-!
# If |x + 2| < 2, then |3x − 2| < 14

The question: if `|x + 2| < 2`, show `|3x − 2| < 14`. From `−4 < x < 0`, `−14 < 3x − 2 < −2`.

Source: https://math.stackexchange.com/questions/2000114
-/

namespace OMA.S_mse_2000114

theorem main : ∀ x : ℝ, |x + 2| < 2 → |3 * x - 2| < 14 := by
  sorry

end OMA.S_mse_2000114
