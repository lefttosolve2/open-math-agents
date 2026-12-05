import OMAStatements.S_mo_387097

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_387097.main := by
  intro A
  simp only [A, Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply, Matrix.transpose_apply]
  simp
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  nlinarith [h3, h2, h8]
