import Mathlib

/-!
# For orthogonal A, B: det(AᵀB − BᵀA) = det(A + B) det(A − B)

The question: for orthogonal matrices `A` and `B`, prove `det(AᵀB − BᵀA) = det(A + B) det(A − B)`. Real `n × n` matrices; orthogonal means `AᵀA = I`. `(A + B)ᵀ(A − B) = I − AᵀB + BᵀA − I = −(AᵀB − BᵀA)`, so `det(AᵀB − BᵀA) = (−1)ⁿ det(A + B) det(A − B)`. For odd `n` the matrix `AᵀB − BᵀA` is skew-symmetric, so its determinant is `0` and both sides vanish.

Source: https://math.stackexchange.com/questions/4622757
-/

namespace OMA.S_mse_4622757

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), A.transpose * A = 1 → B.transpose * B = 1 → (A.transpose * B - B.transpose * A).det = (A + B).det * (A - B).det := by
  sorry

end OMA.S_mse_4622757
