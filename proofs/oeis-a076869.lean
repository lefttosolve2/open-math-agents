import OMAStatements.S_oeis_a076869

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a076869.main := by
  exact And.intro (by decide) (by decide)
