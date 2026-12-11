import Mathlib

/-!
# n² = 4^(log₂ n)

The question asks to show `n² = 4^(log₂ n)`.
Formalized here for positive real `n`.

Source: https://math.stackexchange.com/questions/297001
-/

namespace OMA.S_mse_297001

theorem main : ∀ n : ℝ, 0 < n → n ^ 2 = (4 : ℝ) ^ (Real.logb 2 n) := by
  sorry

end OMA.S_mse_297001
