import OMAStatements.S_oeis_a277506

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a277506.main := by
  intro M hChains n
  exact hChains n
