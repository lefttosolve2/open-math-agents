import OMAStatements.S_oeis_a202056

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a202056.main := by
  intro n h1 h2
  interval_cases n <;> first | decide | norm_num [OMA.S_oeis_a202056.a202056]
