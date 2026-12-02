import OMAStatements.S_oeis_a272688

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a272688.main := by
  intro n hn
  unfold OMA.S_oeis_a272688.a272688
  rw [if_neg (by omega)]
