import Mathlib

/-!
# cbrt(2) - cbrt(4) is algebraic

The question asks to show that `2^(1/3) - 4^(1/3)` is algebraic.
Formalized here as `IsAlgebraic ℚ` of the real number.

Source: https://math.stackexchange.com/questions/1013589
-/

namespace OMA.S_mse_1013589

theorem main : IsAlgebraic ℚ ((2 : ℝ) ^ ((1 : ℝ) / 3) - (4 : ℝ) ^ ((1 : ℝ) / 3)) := by
  sorry

end OMA.S_mse_1013589
