import Mathlib

/-!
# Positive a_n with (a_1+...+a_n)^2 = a_1^3+...+a_n^3 must be a_n = n

The question asks: for a sequence of positive numbers with `(a_1+⋯+a_n)^2 = a_1^3+⋯+a_n^3` for all `n ≥ 1`, prove that `a_n = n` for all `n ≥ 1`.
Formalized here for `a : ℕ → ℝ`, the hypotheses and conclusion taken for indices `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1545745
-/

namespace OMA.S_mse_1545745

theorem main : ∀ a : ℕ → ℝ, (∀ n, 1 ≤ n → 0 < a n) → (∀ n, 1 ≤ n → (∑ i ∈ Finset.Icc 1 n, a i) ^ 2 = ∑ i ∈ Finset.Icc 1 n, a i ^ 3) → ∀ n, 1 ≤ n → a n = n := by
  sorry

end OMA.S_mse_1545745
