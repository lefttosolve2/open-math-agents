import Mathlib

/-!
# A 3 × 3 matrix with det M = 1 and MMᵀ = I has det(M − I) = 0

The question: `M` is a `3 × 3` matrix with `det M = 1` and `MMᵀ = I`; prove `det(M − I) = 0`. Stated for real matrices. `M − I = M − MMᵀ = −M(M − I)ᵀ`, so `det(M − I) = (−1)³ det M det(M − I) = −det(M − I)`.

Source: https://math.stackexchange.com/questions/859743
-/

namespace OMA.S_mse_859743

theorem main : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, M.det = 1 → M * M.transpose = 1 → (M - 1).det = 0 := by
  sorry

end OMA.S_mse_859743
