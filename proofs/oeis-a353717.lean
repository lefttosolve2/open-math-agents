import OMAStatements.S_oeis_a353717

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a353717.main := by
  unfold OMA.S_oeis_a353717.a353717 OMA.S_oeis_a353717.terms
  decide +kernel
