import OMAStatements.S_oeis_a054977

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a054977.main := by
  intro n
  simp [OMA.S_oeis_a054977.a]
