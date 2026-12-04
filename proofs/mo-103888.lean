import OMAStatements.S_mo_103888

-- Problem: mo-103888
-- Upstream: formal-conjectures statements/mo-103888.lean (declaration OMA.S_mo_103888.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Direct evaluation of the distances.
-/

theorem OMA.solution : type_of% @OMA.S_mo_103888.main := by
  norm_num [Real.dist_eq]
