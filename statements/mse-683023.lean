import Mathlib

/-!
# If |xₙ₊₁ − xₙ| < 1/2ⁿ for all large n, then (xₙ) is Cauchy

The question: given that `|x_{n+1} − x_n| < 1/2ⁿ` for all `n > N`, show that the real sequence `(x_n)` is Cauchy. Stated with `n ≥ N`. Shifting the sequence by `N`, consecutive distances are at most `1/2^{n+N} ≤ 1/2ⁿ`, a summable geometric bound.

Source: https://math.stackexchange.com/questions/683023
-/

namespace OMA.S_mse_683023

theorem main : ∀ x : ℕ → ℝ, (∃ N : ℕ, ∀ n ≥ N, |x (n + 1) - x n| < 1 / 2 ^ n) → CauchySeq x := by
  sorry

end OMA.S_mse_683023
