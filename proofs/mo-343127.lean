import OMAStatements.S_mo_343127

-- Problem: mo-343127
-- Upstream: formal-conjectures statements/mo-343127.lean (declaration OMA.S_mo_343127.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Finite check over ZMod 2 x ZMod 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_343127.main := by
  dsimp only
  decide
