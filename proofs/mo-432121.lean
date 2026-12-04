import OMAStatements.S_mo_432121

-- Problem: mo-432121
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_432121.main := by
  intro M hM hpos
  have h1 := (Matrix.isUnit_iff_isUnit_det M).1 hM
  rcases Int.isUnit_iff.1 h1 with h | h
  · exact h
  · omega
