import OMAStatements.S_mo_225548

theorem OMA.solution : type_of% @OMA.S_mo_225548.main := by
  intro k z h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hr hi
  have hk : 0 < 1 + k ^ 2 := by positivity
  have hxy : z.re * z.im = 0 := by nlinarith [sq_nonneg k]
  rcases mul_eq_zero.mp hxy with hx | hy
  · have := sq_nonneg z.im
    nlinarith [sq_nonneg k, sq_nonneg (k * z.im)]
  · exact hy