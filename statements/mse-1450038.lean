import Mathlib

/-!
# Bernoulli: (1+a)^(1/n) <= 1 + a/n for a >= -1

The question asks for a proof of `(1+a)^(1/n) ≤ 1 + a/n` for `a ≥ -1`.
Formalized here: the inequality for a real `a ≥ -1` and a positive natural `n`.

Source: https://math.stackexchange.com/questions/1450038
-/

namespace OMA.S_mse_1450038

theorem main : ∀ a : ℝ, -1 ≤ a → ∀ n : ℕ, 0 < n → (1 + a) ^ ((1 : ℝ) / n) ≤ 1 + a / n := by
  sorry

end OMA.S_mse_1450038
