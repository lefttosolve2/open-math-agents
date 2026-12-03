import OMAStatements.S_mo_39872

-- Problem: Is Dependent Choice equivalent to the statement that every PID is factorial?
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_39872.main := by
  exact fun R [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] => ufm_of_decomposition_of_wfDvdMonoid
