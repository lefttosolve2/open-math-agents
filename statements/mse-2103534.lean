import Mathlib

/-!
# If |x − 2| < 0.01 and |y − 3| < 0.04 then |(x + y) − 5| < 0.05

The question asks: suppose `|x − 2| < 0.01` and `|y − 3| < 0.04`; show that `|(x + y) − 5| < 0.05`.
Formalized here for real `x`, `y`, with the decimals written as fractions.

Source: https://math.stackexchange.com/questions/2103534
-/

namespace OMA.S_mse_2103534

theorem main : ∀ x y : ℝ, |x - 2| < 1 / 100 → |y - 3| < 4 / 100 → |(x + y) - 5| < 5 / 100 := by
  sorry

end OMA.S_mse_2103534
