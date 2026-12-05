import OMAStatements.S_mo_421014

-- Problem: mo-421014
-- Upstream: formal-conjectures statements/mo-421014.lean (declaration OMA.S_mo_421014.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Trivial zeros of the Riemann zeta function.
-/

theorem OMA.solution : type_of% @OMA.S_mo_421014.main := by
  intro n
  rw [riemannZeta_neg_two_mul_nat_add_one, mul_zero]
