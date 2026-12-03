import OMAStatements.S_mo_238793

-- Problem: mo-238793
-- Upstream: formal-conjectures statements/mo-238793.lean (declaration OMA.S_mo_238793.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. x1 = 1, x2 = 0, k = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_238793.main := by
  exact ⟨1, 0, 1, by norm_num, by norm_num, by norm_num⟩
