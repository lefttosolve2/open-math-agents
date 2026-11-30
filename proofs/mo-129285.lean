import OMAStatements.S_mo_129285

-- Problem: mo-129285
-- Upstream: formal-conjectures statements/mo-129285.lean (declaration OMA.S_mo_129285.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. noncommutative ring normalization.
-/

theorem OMA.solution : type_of% @OMA.S_mo_129285.main := by
  intro R _ a b
  noncomm_ring
