import Mathlib

/-!
# If |x| < 1 and |y| < 1 then |(x − y)/(1 − xy)| < 1

The question asks: for real `x`, `y` with `|x| < 1`, `|y| < 1`, show that `|(x − y)/(1 − xy)| < 1`.

Source: https://math.stackexchange.com/questions/241475
-/

namespace OMA.S_mse_241475

theorem main : ∀ x y : ℝ, |x| < 1 → |y| < 1 → |(x - y) / (1 - x * y)| < 1 := by
  sorry

end OMA.S_mse_241475
