import OMAStatements.S_mo_432121

theorem OMA.solution : type_of% @OMA.S_mo_432121.main := by
  intro M hM hpos
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rcases Int.isUnit_iff.mp hdet with h | h
  · exact h
  · omega
