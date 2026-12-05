import OMAStatements.S_mo_301361

-- Problem: mo-301361
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_301361.main := by
  constructor
  · simp [OMA.S_mo_301361.boundary, Matrix.det_fin_one, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · decide
