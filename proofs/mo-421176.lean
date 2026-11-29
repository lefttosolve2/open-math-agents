import OMAStatements.S_mo_421176

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_421176.main := by
  refine ⟨fun a b c => by ring, ?_⟩
  intro x y z h
  exact ⟨x + y, y, 0, by ring, by ring, by linear_combination h⟩
