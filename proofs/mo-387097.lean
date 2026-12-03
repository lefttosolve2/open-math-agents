import OMAStatements.S_mo_387097

theorem OMA.solution : type_of% @OMA.S_mo_387097.main := by
  intro A
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  simp only [A, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_three]
  simp
  rw [show Real.sqrt 3 / 4 * (Real.sqrt 3 / 4) = 3 / 16 by
    rw [div_mul_div_comm, ← sq, h3]; norm_num]
  norm_num
