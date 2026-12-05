import OMAStatements.S_mo_263940

-- Problem: Quasiperiodic continued fractions
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_263940.main := by
  exact fun v => GenContFract.of_convergence v
