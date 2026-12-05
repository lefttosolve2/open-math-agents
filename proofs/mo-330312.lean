import OMAStatements.S_mo_330312

-- Problem: almost magic unitary
-- Upstream: formal-conjectures statements/mo-330312.lean:0 (declaration OMA.S_mo_330312.main)
-- Credit: @archittyagi06 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- For the exact unitary statement, take a diagonal entry of the unitarity identity.
theorem OMA.solution : type_of% @OMA.S_mo_330312.main := by
  intro n R _ _ u projection unitary j
  have diagonal := congrArg (fun M : Matrix (Fin n) (Fin n) R => M j j) unitary
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    fun i => (projection i j).1, fun i => (projection i j).2] using diagonal
