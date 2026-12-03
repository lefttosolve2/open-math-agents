import OMAStatements.S_mo_225548

namespace OMA.P_mo_225548

theorem solution : type_of% @OMA.S_mo_225548.main := by
  intro k z hz
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.zero_re,
    Complex.sub_im, Complex.add_im, Complex.one_im, Complex.zero_im,
    sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
  have hk_pos : 0 < 1 + k * k := by nlinarith
  have hprod : (1 + k * k) * (2 * z.re * z.im) = 0 := by linarith
  have hdiff : (1 + k * k) * (z.re * z.re - z.im * z.im) = 1 := by linarith
  have hri : z.re * z.im = 0 := by nlinarith
  rcases mul_eq_zero.mp hri with hzr | hzi
  · rw [hzr] at hdiff
    nlinarith
  · exact hzi

end OMA.P_mo_225548

theorem OMA.solution : type_of% @OMA.S_mo_225548.main :=
  OMA.P_mo_225548.solution
