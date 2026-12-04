import OMAStatements.S_mo_432121

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_432121.main := by
  intro M hM hd
  rw [Matrix.isUnit_iff_isUnit_det] at hM
  rcases Int.isUnit_iff.mp hM with h | h
  · exact h
  · omega
