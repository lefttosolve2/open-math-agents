import OMAStatements.S_mo_378574

-- Problem: Proving that the Riemann zeta function is zero free on Re=1 using the prime number theorem
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_378574.main := by
  exact fun s a a_1 => riemannZeta_ne_zero_of_one_le_re a
