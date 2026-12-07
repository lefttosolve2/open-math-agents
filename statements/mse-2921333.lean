import Mathlib

/-!
# If Aᵀ = BCD, Bᵀ = CDA, Cᵀ = DAB, Dᵀ = ABC, then S = ABCD satisfies S = S³

The question: real matrices `A, B, C, D` (not necessarily square) satisfy `Aᵀ = BCD`, `Bᵀ = CDA`, `Cᵀ = DAB`, `Dᵀ = ABC`; prove `S = S³` for `S = ABCD`. The index sets are arbitrary finite types, so `S³` is written as `S·S·S`. `Sᵀ = DᵀCᵀBᵀAᵀ = (ABC)(DAB)(CDA)(BCD) = S³`, and `S = A(BCD) = AAᵀ` is symmetric.

Source: https://math.stackexchange.com/questions/2921333
-/

namespace OMA.S_mse_2921333

theorem main : ∀ (m n p q : Type) [Fintype m] [Fintype n] [Fintype p] [Fintype q] (A : Matrix m n ℝ) (B : Matrix n p ℝ) (C : Matrix p q ℝ) (D : Matrix q m ℝ), A.transpose = B * C * D → B.transpose = C * D * A → C.transpose = D * A * B → D.transpose = A * B * C → A * B * C * D = A * B * C * D * (A * B * C * D) * (A * B * C * D) := by
  sorry

end OMA.S_mse_2921333
