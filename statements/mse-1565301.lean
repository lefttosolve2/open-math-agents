import Mathlib

/-!
# x² - 4x - cos x = -8 has no real solutions

The question asks for the number of real solutions of `x² - 4x - cos x = -8`. Answer: none, since `x² - 4x + 8 = (x - 2)² + 4 ≥ 4 > 1 ≥ cos x`.

Source: https://math.stackexchange.com/questions/1565301
-/

namespace OMA.S_mse_1565301

theorem main : ∀ x : ℝ, x ^ 2 - 4 * x - Real.cos x ≠ -8 := by
  sorry

end OMA.S_mse_1565301
