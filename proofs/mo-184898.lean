import OMAStatements.S_mo_184898

-- Problem: mo-184898
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_184898.main := by
  intro a b
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨-x, by linarith⟩
  · rintro ⟨c, rfl⟩
    exact ⟨-c, by ring⟩
