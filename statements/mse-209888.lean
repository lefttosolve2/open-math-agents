import Mathlib

/-!
# n!/(√n)^n >= 1

The question asks to prove `n!/(√n)^n ≥ 1` (equivalently `n! ≥ n^{n/2}`).
Formalized here for every natural `n ≥ 1`, with real values.

Source: https://math.stackexchange.com/questions/209888
-/

namespace OMA.S_mse_209888

theorem main : ∀ n : ℕ, 1 ≤ n → 1 ≤ (n.factorial : ℝ) / (Real.sqrt (n : ℝ)) ^ n := by
  sorry

end OMA.S_mse_209888
