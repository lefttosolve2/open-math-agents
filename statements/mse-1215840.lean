import Mathlib

/-!
# ∑_{k=1}^{2n} (−1)ᵏ k² = (2n + 1)n

The question: prove `∑_{k=1}^{2n} (−1)ᵏ k² = (2n + 1)n` for `n ≥ 1` by induction, and find the slip in an attempt. Going from `2n` to `2n + 2` adds `−(2n + 1)² + (2n + 2)² = 4n + 3`, and `(2n + 1)n + 4n + 3 = (2n + 3)(n + 1)`.

Source: https://math.stackexchange.com/questions/1215840
-/

namespace OMA.S_mse_1215840

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 (2 * n), (-1 : ℤ) ^ k * (k : ℤ) ^ 2 = (2 * (n : ℤ) + 1) * n := by
  sorry

end OMA.S_mse_1215840
