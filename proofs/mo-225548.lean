import OMAStatements.S_mo_225548

theorem OMA.solution : type_of% @OMA.S_mo_225548.main := by
  intro k z hz
  have hpos : (0 : ℝ) < 1 + k ^ 2 := by positivity
  have h1 : z ^ 2 * ((1 + k ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast
    linear_combination hz
  have him := congrArg Complex.im h1
  have hre := congrArg Complex.re h1
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_im, Complex.one_re, mul_zero, add_zero, sub_zero, sq] at him hre
  have him' : 2 * z.re * z.im = 0 := by nlinarith
  have hre' : 0 < z.re * z.re - z.im * z.im := by nlinarith
  by_contra hne
  have hzr : z.re = 0 := by
    rcases mul_eq_zero.mp him' with h0 | h0
    · linarith
    · exact absurd h0 hne
  rw [hzr] at hre'
  nlinarith
