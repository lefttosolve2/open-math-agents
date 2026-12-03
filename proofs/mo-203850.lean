import OMAStatements.S_mo_203850

-- Problem: mo-203850
-- Upstream: formal-conjectures statements/mo-203850.lean (declaration OMA.S_mo_203850.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Finite check over the 27 coefficient triples.
-/

theorem OMA.solution : type_of% @OMA.S_mo_203850.main := by
  decide
