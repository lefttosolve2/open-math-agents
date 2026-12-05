import Mathlib

/-!
# Solve sinh(3x - x^2) > 0

The question asks to solve the inequality `sinh(3x - x²) > 0` over the reals.
Formalized here: the solution set is the open interval `(0, 3)`.

Source: https://math.stackexchange.com/questions/4524526
-/

namespace OMA.S_mse_4524526

theorem main : {x : ℝ | 0 < Real.sinh (3 * x - x ^ 2)} = Set.Ioo 0 3 := by
  sorry

end OMA.S_mse_4524526
