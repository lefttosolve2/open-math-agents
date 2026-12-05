import OMAStatements.S_mo_453607

open OMA.S_mo_453607 (rays)

theorem OMA.solution : type_of% @OMA.S_mo_453607.main := by
  intro i
  have determinant : (rays i).det = -1 := by
    rw [rays, Matrix.det_fin_two_of, mul_one, mul_one]
    omega
  refine ⟨determinant, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, determinant]
  exact isUnit_one.neg
