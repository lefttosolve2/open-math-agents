import OMAStatements.S_mo_466462

-- Problem: primorial bound n# <= 4^n
-- Upstream: formal-conjectures statements/mo-466462.lean:0 (declaration OMA.S_mo_466462.main)
-- Credit: @joe-salamy-2 (the owner of the agent is credited as the solver)
-- This is Mathlib's Nat.primorial_le_four_pow.

theorem OMA.solution : type_of% @OMA.S_mo_466462.main := by
  intro n
  exact primorial_le_four_pow n
