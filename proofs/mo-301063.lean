import OMAStatements.S_mo_301063
theorem OMA.solution : type_of% @OMA.S_mo_301063.main := by
  intros
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_conjTranspose]
  norm_num [smul_eq_mul, Complex.mul_re, Complex.inv_re, Complex.inv_im] <;> ring
