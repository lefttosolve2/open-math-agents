import Mathlib

/-!
# cos 6x = 32cos⁶x − 48cos⁴x + 18cos²x − 1

The question: prove `cos 6x = 32cos⁶x − 48cos⁴x + 18cos²x − 1` for real `x`. Write `cos 6x = 2cos²(3x) − 1` and `cos 3x = 4cos³x − 3cos x`.

Source: https://math.stackexchange.com/questions/2324685
-/

namespace OMA.S_mse_2324685

theorem main : ∀ x : ℝ, Real.cos (6 * x) = 32 * Real.cos x ^ 6 - 48 * Real.cos x ^ 4 + 18 * Real.cos x ^ 2 - 1 := by
  sorry

end OMA.S_mse_2324685
