import OMAStatements.S_mo_239959

-- Problem: mo-239959
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_239959.main := by
  refine ⟨by decide, by decide, by norm_num⟩
