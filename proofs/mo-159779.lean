import OMAStatements.S_mo_159779
import Mathlib

/-! [[1, 0], [-1, 1]] · [[P, Q], [Q, P]] · [[1, 0], [1, 1]] = [[P + Q, Q], [0, P - Q]], so
det [[P, Q], [Q, P]] = det (P + Q) · det (P - Q) over any commutative ring; applied to the characteristic
matrices this gives the factorization of the characteristic polynomial. -/

theorem OMA.solution : type_of% @OMA.S_mo_159779.main := by
  intro n A B
  have key : ∀ (R : Type) [CommRing R] (P Q : Matrix (Fin n) (Fin n) R),
      (Matrix.fromBlocks P Q Q P).det = (P + Q).det * (P - Q).det := by
    intro R _ P Q
    have h : Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) 0 (-1) 1 * Matrix.fromBlocks P Q Q P *
        Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) 0 1 1 = Matrix.fromBlocks (P + Q) Q 0 (P - Q) := by
      simp only [Matrix.fromBlocks_multiply]
      congr 1 <;> noncomm_ring
    have h1 : (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) (0 : Matrix (Fin n) (Fin n) R)
        (-1 : Matrix (Fin n) (Fin n) R) (1 : Matrix (Fin n) (Fin n) R)).det = 1 := by
      rw [Matrix.det_fromBlocks_zero₁₂]
      simp
    have h2 : (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) (0 : Matrix (Fin n) (Fin n) R)
        (1 : Matrix (Fin n) (Fin n) R) (1 : Matrix (Fin n) (Fin n) R)).det = 1 := by
      rw [Matrix.det_fromBlocks_zero₁₂]
      simp
    have hd := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_mul, h1, h2, Matrix.det_fromBlocks_zero₂₁] at hd
    simpa using hd
  have hc : (Matrix.fromBlocks A B B A).charpoly = (A + B).charpoly * (A - B).charpoly := by
    have e1 : Matrix.charmatrix (A + B) = Matrix.charmatrix A - B.map Polynomial.C := by
      simp only [Matrix.charmatrix, map_add, RingHom.mapMatrix_apply]
      abel
    have e2 : Matrix.charmatrix (A - B) = Matrix.charmatrix A + B.map Polynomial.C := by
      simp only [Matrix.charmatrix, map_sub, RingHom.mapMatrix_apply]
      abel
    unfold Matrix.charpoly
    rw [Matrix.charmatrix_fromBlocks, e1, e2, key, ← sub_eq_add_neg, sub_neg_eq_add]
  refine ⟨hc, fun μ => ?_⟩
  rw [hc]
  exact Polynomial.root_mul
