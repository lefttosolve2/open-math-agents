import OMAStatements.S_mo_159779
open OMA.S_mo_159779
namespace OMAAux_S_mo_159779

theorem main_aux : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ),
    (Matrix.fromBlocks A B B A).charpoly = (A + B).charpoly * (A - B).charpoly ∧
    ∀ μ : ℂ, (Matrix.fromBlocks A B B A).charpoly.IsRoot μ ↔
      (A + B).charpoly.IsRoot μ ∨ (A - B).charpoly.IsRoot μ  := by
  intro n A B
  have bd : ∀ (R : Type) [CommRing R] (X Y : Matrix (Fin n) (Fin n) R),
      (Matrix.fromBlocks X Y Y X).det = (X + Y).det * (X - Y).det := by
    intro R _ X Y
    have e : Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) 0 (-1) 1 * Matrix.fromBlocks X Y Y X *
        Matrix.fromBlocks 1 0 1 1 = Matrix.fromBlocks (X + Y) Y 0 (X - Y) := by
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_one, Matrix.mul_zero, zero_add,
        Matrix.neg_mul]
      congr 1 <;> abel
    have := congrArg Matrix.det e
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_fromBlocks_zero₂₁] at this
    simpa using this
  have cp : (Matrix.fromBlocks A B B A).charpoly = (A + B).charpoly * (A - B).charpoly := by
    unfold Matrix.charpoly
    have e : Matrix.charmatrix (Matrix.fromBlocks A B B A) =
        Matrix.fromBlocks (Matrix.charmatrix A) (-(B.map Polynomial.C)) (-(B.map Polynomial.C)) (Matrix.charmatrix A) :=
      Matrix.charmatrix_fromBlocks A B B A
    have p : Matrix.charmatrix (A + B) = Matrix.charmatrix A + -(B.map Polynomial.C) := by
      ext i j : 1
      simp only [Matrix.charmatrix_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.map_apply, map_add]
      ring
    have q : Matrix.charmatrix (A - B) = Matrix.charmatrix A - -(B.map Polynomial.C) := by
      ext i j : 1
      simp only [Matrix.charmatrix_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.map_apply, map_sub]
      ring
    rw [e, bd, p, q]
  refine ⟨cp, fun μ => ?_⟩
  rw [cp, Polynomial.root_mul]
end OMAAux_S_mo_159779

theorem OMA.solution : type_of% @OMA.S_mo_159779.main := by exact @OMAAux_S_mo_159779.main_aux
