import OMAStatements.S_mo_453607

open OMA.S_mo_453607
theorem OMA.solution : type_of% @OMA.S_mo_453607.main := by
  intro i
  have hd : (rays i).det = -1 := by simp [rays, Matrix.det_fin_two] <;> ring
  exact ⟨hd, (Matrix.isUnit_iff_isUnit_det _).mpr (by simp [hd])⟩
