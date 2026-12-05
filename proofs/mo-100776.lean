import OMAStatements.S_mo_100776

-- Problem: braids and dynamics of roots of a polynomial
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_100776.main := by
  exact fun f a => Complex.exists_root a
