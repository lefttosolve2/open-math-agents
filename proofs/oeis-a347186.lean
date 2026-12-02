import OMAStatements.S_oeis_a347186

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a347186.main := by
  intro k hk
  interval_cases k <;> simp [OMA.S_oeis_a347186.a347186, OMA.S_oeis_a347186.terms]
