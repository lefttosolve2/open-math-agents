import OMAStatements.S_mo_242219

-- Problem: mo-242219
-- Upstream: formal-conjectures statements/mo-242219.lean (declaration OMA.S_mo_242219.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Finite check of all 16 Boolean functions of two variables.
-/

theorem OMA.solution : type_of% @OMA.S_mo_242219.main := by
  decide
