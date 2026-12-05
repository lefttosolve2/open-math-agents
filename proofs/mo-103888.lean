import OMAStatements.S_mo_103888

-- Problem: mo-103888
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_103888.main := by
  norm_num [Real.dist_eq]
