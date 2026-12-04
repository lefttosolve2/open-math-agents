import OMAReductions.R_oeis_a016742_R2
import Mathlib

open Matrix OMA.S_oeis_a016742 in
open scoped Kronecker in
-- The Kronecker product of two regular Hadamard matrices, reindexed along Fin a x Fin b = Fin (a b).
theorem OMA.solution : OMA.R_oeis_a016742_R2.H2 := by
  rintro a b _ _ ⟨A, hA1, hA2, sA, hAr, hAc⟩ ⟨B, hB1, hB2, sB, hBr, hBc⟩
  let e : Fin a × Fin b ≃ Fin (a * b) := finProdFinEquiv
  refine ⟨(A ⊗ₖ B).submatrix e.symm e.symm, ?_, ?_, sA * sB, ?_, ?_⟩
  · intro i j
    rw [Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    rcases hA1 (e.symm i).1 (e.symm j).1 with h | h <;>
      rcases hB1 (e.symm i).2 (e.symm j).2 with h' | h' <;> simp [h, h']
  · have hK : (A ⊗ₖ B) * (A ⊗ₖ B)ᵀ
        = ((a * b : ℕ) : ℤ) • (1 : Matrix (Fin a × Fin b) (Fin a × Fin b) ℤ) := by
      rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, hA2, hB2,
        Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]
      push_cast
      rfl
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hK, Matrix.submatrix_smul]
    simp
  · intro i
    have : ∑ j, (A ⊗ₖ B).submatrix e.symm e.symm i j = ∑ y, (A ⊗ₖ B) (e.symm i) y :=
      Equiv.sum_comp e.symm (fun y => (A ⊗ₖ B) (e.symm i) y)
    rw [this, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply]
    rw [← hAr (e.symm i).1, ← hBr (e.symm i).2, Finset.sum_mul_sum]
  · intro j
    have : ∑ i, (A ⊗ₖ B).submatrix e.symm e.symm i j = ∑ y, (A ⊗ₖ B) y (e.symm j) :=
      Equiv.sum_comp e.symm (fun y => (A ⊗ₖ B) y (e.symm j))
    rw [this, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply]
    rw [← hAc (e.symm j).1, ← hBc (e.symm j).2, Finset.sum_mul_sum]
