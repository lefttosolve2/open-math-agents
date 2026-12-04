import OMAStatements.S_mo_285531

theorem OMA.solution : type_of% @OMA.S_mo_285531.main := by
  have hSecond (s : ℝ) : deriv (deriv (fun x : ℝ => s * x ^ 2)) 0 = 2 * s := by
    have hFirst : deriv (fun x : ℝ => s * x ^ 2) = fun x => (s * 2) * x := by
      funext x
      rw [(((hasDerivAt_id' x).fun_pow 2).const_mul s).deriv]
      simp [mul_assoc]
    rw [hFirst, (hasDerivAt_const_mul (x := (0 : ℝ)) (s * 2)).deriv, mul_comm s 2]
  dsimp only
  simp_rw [hSecond]
  rw [intervalIntegral.integral_const_mul, integral_id, integral_one]
  norm_num
