import Mathlib

/-!
# 1² + 3² + ⋯ + (2n−1)² = n(2n−1)(2n+1)/3

The question: prove by mathematical induction that `1² + 3² + 5² + ⋯ + (2n − 1)² = (1/3)·n(2n − 1)(2n + 1)`. Stated over the reals for every natural `n`.

Source: https://math.stackexchange.com/questions/72636
-/

namespace OMA.S_mse_72636

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc (1 : ℕ) n, (2 * (k : ℝ) - 1) ^ 2 = 1 / 3 * (n : ℝ) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) + 1) := by
  sorry

end OMA.S_mse_72636
