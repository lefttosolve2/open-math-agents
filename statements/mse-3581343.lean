import Mathlib

/-!
# Solution set of |3x − 1| + |2x − 3| − |x + 5| < 2

The question asks to solve `|3x − 1| + |2x − 3| − |x + 5| < 2` over the reals. The solution set is `−1/2 < x < 11/4`.

Source: https://math.stackexchange.com/questions/3581343
-/

namespace OMA.S_mse_3581343

theorem main : ∀ x : ℝ, |3 * x - 1| + |2 * x - 3| - |x + 5| < 2 ↔ -1 / 2 < x ∧ x < 11 / 4 := by
  sorry

end OMA.S_mse_3581343
