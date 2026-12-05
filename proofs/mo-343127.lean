import OMAStatements.S_mo_343127

-- Problem: mo-343127
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_343127.main := by
  intro T
  simp only [T]
  decide
