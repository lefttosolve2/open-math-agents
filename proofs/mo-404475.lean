import OMAStatements.S_mo_404475

theorem OMA.solution : type_of% @OMA.S_mo_404475.main := by
  intro d
  have h1 : (2 : ℂ) * Real.pi * Complex.I * ((1 : ℂ)^2 / (2 * 2)) = (Real.pi : ℂ) / 2 * Complex.I := by ring
  have h2 : (2 : ℂ) * Real.pi * Complex.I * ((2 : ℂ)^2 / (2 * 2)) = 2 * Real.pi * Complex.I := by ring
  have he : Complex.exp (2 * Real.pi * Complex.I * (1 / 4)) = Complex.I := by
    convert Complex.exp_pi_div_two_mul_I using 1 <;> ring
  norm_num [Finset.sum_Icc_succ_top, h1, h2, he, Complex.exp_pi_div_two_mul_I, Complex.exp_two_pi_mul_I]