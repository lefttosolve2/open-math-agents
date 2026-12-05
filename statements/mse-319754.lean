import Mathlib

/-!
# 1 + Σ (Π_{j<k}(1+w_j))·w_k ≤ Π (1+w_k)

The question asks to prove `1 + Σ_{k=0}^{n-1} (Π_{j=0}^{k-1} (1+w_j))·w_k ≤ Π_{k=0}^{n-1} (1+w_k)` for a nonnegative real sequence `(w_n)`. (The two sides are in fact equal: the sum telescopes.)

Source: https://math.stackexchange.com/questions/319754
-/

namespace OMA.S_mse_319754

theorem main : ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n) → ∀ n : ℕ, 1 + ∑ k ∈ Finset.range n, (∏ j ∈ Finset.range k, (1 + w j)) * w k ≤ ∏ k ∈ Finset.range n, (1 + w k) := by
  sorry

end OMA.S_mse_319754
