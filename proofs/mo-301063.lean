import OMAStatements.S_mo_301063

theorem OMA.solution : type_of% @OMA.S_mo_301063.main := by
  intro n A
  simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.add_apply,
    Matrix.conjTranspose_apply, smul_eq_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  norm_num
  ring
