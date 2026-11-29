import OMAStatements.S_oeis_a340706

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a340706.main := by
  intro n
  exact Nat.zero_le _
