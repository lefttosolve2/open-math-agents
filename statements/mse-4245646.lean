import Mathlib

/-!
# 1/3 + 1/9 + ⋯ + 1/3ⁿ < 1/2

The question asks to prove that for every positive integer `n`, `1/3 + 1/9 + ⋯ + 1/3ⁿ < 1/2`.
Formalized here with the sum written as `∑_{i < n} 1/3^(i+1)` over ℝ.

Source: https://math.stackexchange.com/questions/4245646
-/

namespace OMA.S_mse_4245646

theorem main : ∀ n : ℕ, 0 < n → ∑ i ∈ Finset.range n, (1 : ℝ) / 3 ^ (i + 1) < 1 / 2 := by
  sorry

end OMA.S_mse_4245646
