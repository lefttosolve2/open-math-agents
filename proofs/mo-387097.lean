import OMAStatements.S_mo_387097

theorem OMA.solution : type_of% @OMA.S_mo_387097.main := by
  norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h8 := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
  nlinarith