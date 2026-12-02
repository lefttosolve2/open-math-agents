import Mathlib

/-!
# exp(1/(n+1)) - 1 - 1/n ≤ 0

The question asks for a proof of `e^(1/(n+1)) - 1 - 1/n ≤ 0`.
Formalized here: for every positive natural number `n`, `Real.exp (1 / (n + 1)) - 1 - 1 / n ≤ 0`.

Source: https://math.stackexchange.com/questions/1628462
-/

namespace OMA.S_mse_1628462

theorem main : ∀ n : ℕ, 0 < n → Real.exp (1 / ((n : ℝ) + 1)) - 1 - 1 / (n : ℝ) ≤ 0 := by
  sorry

end OMA.S_mse_1628462
