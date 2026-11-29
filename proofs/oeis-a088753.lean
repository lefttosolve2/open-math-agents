import OMAStatements.S_oeis_a088753

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a088753.main := by
  intro n hn hn'
  have h : n - 1 < 35 := by omega
  simp only [OMA.S_oeis_a088753.a]
  interval_cases n <;> norm_num [List.getD]
