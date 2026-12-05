import OMAStatements.S_mo_253544

theorem OMA.solution : type_of% @OMA.S_mo_253544.main := by
  intro a
  have h := integral_cexp_quadratic (b := (-1 : ℂ)) (by norm_num)
    (Complex.I * (a : ℂ)) 0
  simp only [neg_neg, div_one, add_zero, zero_sub, neg_one_mul] at h
  simp_rw [← Complex.exp_add]
  rw [show (fun t : ℝ => Complex.exp (Complex.I * (a : ℂ) * t + -(t : ℂ)^2)) =
    (fun t : ℝ => Complex.exp (-(t : ℂ)^2 + Complex.I * (a : ℂ) * t)) by
      funext t
      rw [add_comm]]
  convert h using 3
  rw [mul_pow, Complex.I_sq]
  ring
