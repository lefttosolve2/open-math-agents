import OMAStatements.S_mo_221884

-- Problem: mo-221884
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_221884.main := by
  intro x y
  refine ⟨by ring, by ring, ?_⟩
  intro h
  have : 0 < x^2 + y^2 := by
    rcases h with h | h
    · have : 0 < x^2 := by positivity
      nlinarith [sq_nonneg y]
    · have : 0 < y^2 := by positivity
      nlinarith [sq_nonneg x]
  nlinarith
