import Mathlib

open scoped Matrix

/-!
# Simultaneous pairwise SVD alignment in orthogonal Procrustes minimization

MathOverflow question 412564 derives the optimal alignment conditions for
individual cross terms and asks about extending the method to all blocks.
This is the simultaneous feasibility claim for the system in the final
paragraph, with singular values supplied by diagonal matrices.
https://mathoverflow.net/questions/412564
-/

namespace OMA.S_mo_412564

theorem main : ∀ (n d m : ℕ) (Ω : Fin n → Matrix (Fin d) (Fin m) ℝ)
    (U V : Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ)
    (σ : Fin n → Fin n → Fin d → ℝ),
    (∀ i j, i < j →
      (U i j)ᵀ * U i j = 1 ∧ (V i j)ᵀ * V i j = 1 ∧
      (∀ k, 0 ≤ σ i j k) ∧
      Ω i * (Ω j)ᵀ = U i j * Matrix.diagonal (σ i j) * (V i j)ᵀ) →
    ∃ R : Fin n → Matrix (Fin d) (Fin d) ℝ,
      (∀ i, (R i)ᵀ * R i = 1) ∧
      (∀ i j, i < j → R i * U i j = -(R j * V i j)) := by
  sorry

end OMA.S_mo_412564
