import OMAStatements.S_mo_387097

theorem OMA.solution : type_of% @OMA.S_mo_387097.main := by
  dsimp only
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val']
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  intro h
  have h3' : (Real.sqrt 3 / 4) * (Real.sqrt 3 / 4) = 3 / 16 := by
    rw [div_mul_div_comm, h3]; norm_num
  linarith
