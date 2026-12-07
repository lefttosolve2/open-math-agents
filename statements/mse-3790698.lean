import Mathlib

/-!
# (1 + 2 + ⋯ + k)/(1² + 2² + ⋯ + k²) = 3/(2k + 1)

The question: show that the quotient of `∑_{n=1}^k n` by `∑_{n=1}^k n²` is `3/(2k + 1)`, for `k ≥ 1`. By induction the sums are `k(k + 1)/2` and `k(k + 1)(2k + 1)/6`.

Source: https://math.stackexchange.com/questions/3790698
-/

namespace OMA.S_mse_3790698

theorem main : ∀ k : ℕ, 1 ≤ k → (∑ n ∈ Finset.Icc 1 k, (n : ℝ)) / (∑ n ∈ Finset.Icc 1 k, (n : ℝ) ^ 2) = 3 / (2 * k + 1) := by
  sorry

end OMA.S_mse_3790698
