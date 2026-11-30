import OMAStatements.S_oeis_a118286

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a118286.main := by
  intro k hk
  unfold OMA.S_oeis_a118286.a
  split_ifs <;> omega
