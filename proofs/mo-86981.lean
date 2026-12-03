import OMAStatements.S_mo_86981
import Mathlib

/-!
The columns of a square matrix over a field are linearly independent exactly when the matrix is
invertible, that is when its determinant is nonzero. The determinant is multiplicative, the
determinant of a block diagonal matrix is the product of the determinants of the blocks, and an
integer matrix with unit determinant has determinant `1` or `-1`.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_86981.main := by
  intro n V
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_eq_zero, Matrix.linearIndependent_cols_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not]
  · intro C
    rw [Matrix.det_mul, Matrix.det_blockDiagonal, abs_mul, Finset.abs_prod]
  · intro U hU
    have h1 : (U.map (Int.castRingHom ℝ)).det = ((U.det : ℤ) : ℝ) :=
      ((Int.castRingHom ℝ).map_det U).symm
    rw [Matrix.det_mul, h1, abs_mul]
    rcases Int.isUnit_iff.mp hU with h | h
    · rw [h, Int.cast_one, abs_one, one_mul]
    · rw [h, Int.cast_neg, Int.cast_one, abs_neg, abs_one, one_mul]
