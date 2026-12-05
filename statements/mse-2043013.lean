import Mathlib

/-!
# x² sin x + x cos x + x² + 1/2 > 0 for all real x

The question (1995 Indian RMO): prove that `x² sin x + x cos x + x² + 1/2 > 0` for all real `x`.

Source: https://math.stackexchange.com/questions/2043013
-/

namespace OMA.S_mse_2043013

theorem main : ∀ x : ℝ, x ^ 2 * Real.sin x + x * Real.cos x + x ^ 2 + 1 / 2 > 0 := by
  sorry

end OMA.S_mse_2043013
