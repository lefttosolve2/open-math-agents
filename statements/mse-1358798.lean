import Mathlib

/-!
# Σ_{n=1}^{2N} (−1)^(n−1)/n = Σ_{n=1}^{N} 1/(N+n)

The question: prove that for all `N ∈ ℕ`, `Σ_{n=1}^{2N} (−1)^(n−1)/n = Σ_{n=1}^{N} 1/(N + n)`. Both sums are written over `Finset.range` with the index shifted by one: the left side as `Σ_{n<2N} (−1)^n/(n + 1)` and the right side as `Σ_{n<N} 1/(N + n + 1)`.

Source: https://math.stackexchange.com/questions/1358798
-/

namespace OMA.S_mse_1358798

theorem main : ∀ N : ℕ, ∑ n ∈ Finset.range (2 * N), (-1 : ℝ) ^ n / ((n : ℝ) + 1) = ∑ n ∈ Finset.range N, 1 / ((N : ℝ) + n + 1) := by
  sorry

end OMA.S_mse_1358798
