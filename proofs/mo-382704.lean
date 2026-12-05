import OMAStatements.S_mo_382704

-- Problem: mo-382704
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_382704.main := by
  refine ⟨by simp, by simp, by simp, Module.finrank_self ℂ⟩
