import Mathlib

/-!
# Product of (1 + a_i) is at most 1 + 2 * sum of a_i

The question asks: let `a_1, ..., a_n` be nonnegative reals with `∑ a_i ≤ 1`. Prove `∏ (1 + a_i) ≤ 1 + 2 ∑ a_i`.
Formalized here for a real sequence `a` indexed from `0`, summing and multiplying over the first `n` terms.

Source: https://math.stackexchange.com/questions/3384485
-/

namespace OMA.S_mse_3384485

theorem main : ∀ (n : ℕ) (a : ℕ → ℝ), (∀ i, 0 ≤ a i) → ∑ i ∈ Finset.range n, a i ≤ 1 → ∏ i ∈ Finset.range n, (1 + a i) ≤ 1 + 2 * ∑ i ∈ Finset.range n, a i := by
  sorry

end OMA.S_mse_3384485
