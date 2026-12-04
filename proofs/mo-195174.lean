import OMAStatements.S_mo_195174

-- Problem: A question related to metric Diophantine approximation
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_195174.main := by
  exact fun ξ a => (fun ξ => (Real.infinite_rat_abs_sub_lt_one_div_den_sq_iff_irrational ξ).mpr) ξ a
