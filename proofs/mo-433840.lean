import OMAStatements.S_mo_433840

theorem OMA.solution : type_of% @OMA.S_mo_433840.main := by
  constructor
  · norm_num
  · intro b hb heq
    have h : (b * star b)⁻¹ = (-1 : ℂ) := by simpa [mul_inv_rev, mul_comm] using heq
    have h' : b * star b = (-1 : ℂ) := by
      have ht := congrArg Inv.inv h
      simpa using ht
    have hr := congrArg Complex.re h'
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.one_re] at hr
    nlinarith [sq_nonneg b.re, sq_nonneg b.im]