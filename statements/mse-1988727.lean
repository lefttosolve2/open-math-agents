import Mathlib

/-!
# 1/2^n < 1/n for n >= 1

The question asks for an inductive proof that `1/2^n < 1/n`.
Formalized here: that inequality in the reals for every `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1988727
-/

namespace OMA.S_mse_1988727

theorem main : ∀ n : ℕ, 1 ≤ n → (1 : ℝ) / 2 ^ n < 1 / n := by
  sorry

end OMA.S_mse_1988727
