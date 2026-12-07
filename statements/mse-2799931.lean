import Mathlib

/-!
# If |xₙ − xₖ| ≤ n/k² for all n, k, then (xₙ) is Cauchy

The question: suppose `|xₙ − xₖ| ≤ n/k²` for all `n` and `k`; show that `(xₙ)` is Cauchy. The indices are positive integers, as in the question (`n/k²` needs `k ≥ 1`), so the hypothesis is stated for `n, k ≥ 1`. For `k ≥ N ≥ 1`, swapping the roles gives `|x_k − x_N| ≤ N/k² ≤ 1/k ≤ 1/N`.

Source: https://math.stackexchange.com/questions/2799931
-/

namespace OMA.S_mse_2799931

theorem main : ∀ x : ℕ → ℝ, (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → |x n - x k| ≤ n / k ^ 2) → CauchySeq x := by
  sorry

end OMA.S_mse_2799931
