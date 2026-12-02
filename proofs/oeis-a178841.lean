import OMAStatements.S_oeis_a178841

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a178841.main := by
  intro n h1 hn
  interval_cases n <;> simp [OMA.S_oeis_a178841.a178841]
