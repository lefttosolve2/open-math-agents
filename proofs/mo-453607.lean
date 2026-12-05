import OMAStatements.S_mo_453607
import Mathlib

/-!
The determinant of `!![i-1, i; 1, 1]` is `(i-1) - i = -1`, which is a unit of `ℤ`,
so the matrix is invertible.
-/

theorem OMA.solution : type_of% @OMA.S_mo_453607.main := by
  intro i
  have hd : (OMA.S_mo_453607.rays i).det = -1 := by
    rw [OMA.S_mo_453607.rays, Matrix.det_fin_two_of]
    ring
  refine ⟨hd, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, hd]
  exact isUnit_one.neg
