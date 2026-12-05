import OMAStatements.S_mo_432121

theorem OMA.solution : type_of% @OMA.S_mo_432121.main := by
  intro M hunit hpos
  have hd : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  have h := Int.isUnit_iff_abs_eq.mp hd
  rw [abs_of_pos hpos] at h
  exact h