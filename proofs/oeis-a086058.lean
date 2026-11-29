import OMAStatements.S_oeis_a086058

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a086058.main := by
  norm_num [OMA.S_oeis_a086058.main, OMA.S_oeis_a086058.a]
