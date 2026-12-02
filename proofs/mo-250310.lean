import OMAStatements.S_mo_250310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_250310.main := by
  intro n r hrn H α
  have hW : (∑ i : Fin r, α i • Matrix.vecMulVec (fun j => H j i) (fun j => star (H j i)))
      = H * Matrix.diagonal α * H.conjTranspose := by
    ext a b
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.diagonal,
      Matrix.conjTranspose_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have key : ∀ (A : Matrix (Fin n) (Fin r) ℂ) (B : Matrix (Fin r) (Fin n) ℂ),
      (A * B).charpoly = Polynomial.X ^ (n - r) * (B * A).charpoly := by
    intro A B
    have := Matrix.charpoly_mul_comm_of_le A B (by simpa using hrn)
    simpa using this
  refine ⟨hW, ?_, key _ _⟩
  rw [hW, Matrix.mul_assoc, key, Matrix.mul_assoc]
