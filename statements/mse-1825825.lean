import Mathlib

/-!
# 1 + 2q + 3q² + ⋯ + nqⁿ⁻¹ = (1 − (n + 1)qⁿ + nqⁿ⁺¹)/(1 − q)²

The question: prove `1 + 2q + 3q² + ⋯ + nq^{n−1} = (1 − (n + 1)qⁿ + nq^{n+1})/(1 − q)²`. Stated for real `q ≠ 1` (the right side is undefined at `q = 1`), with the sum written as `Σ_{k<n} (k + 1)qᵏ`. Induction on `n` after clearing the denominator.

Source: https://math.stackexchange.com/questions/1825825
-/

namespace OMA.S_mse_1825825

theorem main : ∀ (q : ℝ) (n : ℕ), q ≠ 1 → ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * q ^ k = (1 - ((n : ℝ) + 1) * q ^ n + (n : ℝ) * q ^ (n + 1)) / (1 - q) ^ 2 := by
  sorry

end OMA.S_mse_1825825
