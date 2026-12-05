import OMAStatements.S_mo_249475

-- Problem: mo-249475
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_249475.main := by
  dsimp only
  refine ⟨by decide, by decide, by decide⟩
