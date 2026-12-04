import Mathlib

/-!
# 1/(1+n²) < ln(1 + 1/n) < 1/√n

The question asks to prove `1/(1 + n²) < ln(1 + 1/n) < 1/√n` for `n > 0`.
Formalized here for positive integers `n` (the setting of the series comparison in the question).

Source: https://math.stackexchange.com/questions/2604662
-/

namespace OMA.S_mse_2604662

theorem main : ∀ n : ℕ, 0 < n → 1 / (1 + (n : ℝ) ^ 2) < Real.log (1 + 1 / n) ∧ Real.log (1 + 1 / n) < 1 / Real.sqrt n := by
  sorry

end OMA.S_mse_2604662
