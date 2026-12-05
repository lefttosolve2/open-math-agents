import Mathlib

/-!
# Subspaces V, W of ℝⁿ with dim V + dim W > n share a nonzero vector

The question: if `dim(V) + dim(W) > dim(ℝⁿ)` for subspaces `V, W` of `ℝⁿ`, show that some nonzero vector is in both `V` and `W`. Since `dim(V + W) + dim(V ∩ W) = dim V + dim W` and `dim(V + W) ≤ n`, `dim(V ∩ W) > 0`.

Source: https://math.stackexchange.com/questions/582871
-/

namespace OMA.S_mse_582871

theorem main : ∀ (n : ℕ) (V W : Submodule ℝ (Fin n → ℝ)), n < Module.finrank ℝ V + Module.finrank ℝ W → ∃ x ∈ V ⊓ W, x ≠ 0 := by
  sorry

end OMA.S_mse_582871
