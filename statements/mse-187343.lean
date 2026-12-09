import Mathlib

/-!
# |x − 3| − |x − 4| < x exactly when x > −1

The question: solve the inequality `|x − 3| − |x − 4| < x` over the reals. The solution set is `x > −1`. For `x < 3` the left side is `−1`; for `3 ≤ x < 4` it is `2x − 7 < x`; for `x ≥ 4` it is `1 < x`.

Source: https://math.stackexchange.com/questions/187343
-/

namespace OMA.S_mse_187343

theorem main : ∀ x : ℝ, |x - 3| - |x - 4| < x ↔ -1 < x := by
  sorry

end OMA.S_mse_187343
