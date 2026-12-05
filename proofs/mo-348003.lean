import OMAStatements.S_mo_348003

-- Problem: mo-348003
-- Upstream: formal-conjectures statements/mo-348003.lean (declaration OMA.S_mo_348003.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. numeric evaluation; every term of the series has the factor 0^(n+1) = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_348003.main := by
  refine ⟨by norm_num [Real.sqrt_one], fun m => by simp⟩
