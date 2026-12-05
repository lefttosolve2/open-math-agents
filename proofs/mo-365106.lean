import OMAStatements.S_mo_365106

-- Problem: mo-365106
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_365106.main := by
  dsimp only
  decide +kernel
