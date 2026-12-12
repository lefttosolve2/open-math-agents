import Mathlib

/-!
# Minimum value of 9 sec^2 x + cos^2 x

The question asks for the minimum value of `9 sec^2 x + cos^2 x` (AM-GM gives a bound that is not attained).
Formalized here: with `sec^2 x = 1 / cos^2 x`, the least value over all `x` with `cos x ≠ 0` is `10`, attained at `x = 0`.

Source: https://math.stackexchange.com/questions/1215842
-/

namespace OMA.S_mse_1215842

theorem main : IsLeast {z : ℝ | ∃ x : ℝ, Real.cos x ≠ 0 ∧ z = 9 / Real.cos x ^ 2 + Real.cos x ^ 2} 10 := by
  sorry

end OMA.S_mse_1215842
