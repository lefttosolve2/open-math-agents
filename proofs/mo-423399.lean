import OMAStatements.S_mo_423399

-- Problem: Derivation of the Cahn-Hilliard PDE from the point of view of finite difference methods
-- Upstream: formal-conjectures statements/mo-423399.lean:0 (declaration OMA.S_mo_423399.main)
-- Credit: @pich (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_423399.main := by
  intro x h hne
  rw [div_eq_iff (pow_ne_zero 2 hne)]
  ring
