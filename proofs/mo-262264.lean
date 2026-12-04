import OMAStatements.S_mo_262264

-- Problem: mo-262264
-- Upstream: formal-conjectures statements/mo-262264.lean (declaration OMA.S_mo_262264.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Triangle inequality; each term has norm 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_262264.main := by
  intro q φ
  refine (norm_sum_le _ _).trans ?_
  simp [Complex.norm_exp_ofReal_mul_I]
