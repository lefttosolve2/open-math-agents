import Mathlib

/-!
# 1/(a_1+1) + ... + 1/(a_n+1) < 2 for a_1 = 1/2, a_n = a_(n-1)^2 + a_(n-1)

The question asks: the sequence `a_n` is defined by `a_1 = 1/2` and `a_n = a_{n-1}^2 + a_{n-1}` for `n ≥ 2`; prove that `1/(a_1+1) + 1/(a_2+1) + ⋯ + 1/(a_n+1) < 2` for all `n ≥ 1`.
Formalized here for a real sequence `a : ℕ → ℝ` (the index `0` is unused).

Source: https://math.stackexchange.com/questions/3762025
-/

namespace OMA.S_mse_3762025

theorem main : ∀ a : ℕ → ℝ, a 1 = 1 / 2 → (∀ n, 2 ≤ n → a n = a (n - 1) ^ 2 + a (n - 1)) → ∀ n, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, 1 / (a k + 1) < 2 := by
  sorry

end OMA.S_mse_3762025
