import OMAStatements.S_oeis_a194441

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a194441.main := by
  intro k j hj₁ hj₂ hj₃
  apply Set.mem_range_self
