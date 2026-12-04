import OMAStatements.S_mo_159779
import Mathlib

/-- Over any commutative ring, det [[A, B], [B, A]] = det (A + B) * det (A - B). -/
theorem OMA.det_fromBlocks_swap {R : Type*} [CommRing R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    (Matrix.fromBlocks A B B A).det = (A + B).det * (A - B).det := by
  have h : Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) 0 (-1) 1 * Matrix.fromBlocks A B B A
      * Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) 0 1 1
      = Matrix.fromBlocks (A + B) B 0 (A - B) := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · simp
    · simp
    · simp
      abel
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_fromBlocks_zero₂₁] at h2
  simpa using h2

theorem OMA.solution : type_of% @OMA.S_mo_159779.main := by
  intro n A B
  have h1 : (Matrix.fromBlocks A B B A).charpoly = (A + B).charpoly * (A - B).charpoly := by
    have e1 : Matrix.charmatrix A + -(B.map (Polynomial.C : ℂ →+* Polynomial ℂ))
        = Matrix.charmatrix (A + B) := by
      ext i j
      simp only [Matrix.charmatrix_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.map_apply,
        map_add]
      ring
    have e2 : Matrix.charmatrix A - -(B.map (Polynomial.C : ℂ →+* Polynomial ℂ))
        = Matrix.charmatrix (A - B) := by
      ext i j
      simp only [Matrix.charmatrix_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.map_apply,
        map_sub]
      ring
    unfold Matrix.charpoly
    rw [Matrix.charmatrix_fromBlocks, OMA.det_fromBlocks_swap, e1, e2]
  refine ⟨h1, fun μ => ?_⟩
  rw [h1]
  exact Polynomial.root_mul
