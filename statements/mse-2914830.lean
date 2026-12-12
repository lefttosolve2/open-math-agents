import Mathlib

/-!
# 1/2 + 2/2² + ⋯ + n/2ⁿ < 2

The question: prove `1/2¹ + 2/2² + ⋯ + n/2ⁿ < 2` by induction. Induction on the exact value `∑_{k=1}^{n} k/2ᵏ = 2 − (n + 2)/2ⁿ`, whose last term is positive.

Source: https://math.stackexchange.com/questions/2914830
-/

namespace OMA.S_mse_2914830

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / 2 ^ k < 2 := by
  sorry

end OMA.S_mse_2914830
