import OMAStatements.S_mo_234187

-- Problem: mo-234187
-- Upstream: formal-conjectures statements/mo-234187.lean (declaration OMA.S_mo_234187.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. (a-d)^2+(b+c)^2 >= 0 gives the sum of squares >= 2(ad-bc) = 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_234187.main := by
  refine ⟨fun a b c d h => ?_, by norm_num⟩
  nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)]
