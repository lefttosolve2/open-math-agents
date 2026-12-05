import Mathlib

/-!
# Σ_{i=1}^{2ⁿ} 1/i ≥ 1 + n/2

The question: prove that `Σ_{i=1}^{2ⁿ} 1/i ≥ 1 + n/2` for every natural number `n`.

Source: https://math.stackexchange.com/questions/1092367
-/

namespace OMA.S_mse_1092367

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.Icc (1 : ℕ) (2 ^ n), (1 : ℝ) / i ≥ 1 + (n : ℝ) / 2 := by
  sorry

end OMA.S_mse_1092367
