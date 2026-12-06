import OMAStatements.S_mo_312087

-- Problem: Residues and Gysin long exact for open varieties
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_312087.main := by
  exact fun c w R a => circleIntegral.integral_sub_inv_of_mem_ball a
