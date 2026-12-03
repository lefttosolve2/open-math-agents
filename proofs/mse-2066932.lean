import OMAStatements.S_mse_2066932

theorem OMA.solution : type_of% @OMA.S_mse_2066932.main := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    set s := Real.sqrt 2
    have hu : 9*(1-2*s)^2/(1+s)^4 = 2241 - 1584*s := by
      rw [div_eq_iff (by positivity)]
      linear_combination (1584*s^3 + 4095*s^2 + 3708*s + 1116) * hs
    have hv : 3/(4*s)*(1+s) = (3*s+6)/8 := by
      field_simp
      linear_combination (-12) * hs
    rw [hu, hv]
    constructor
    · linear_combination (1584^2) * hs
    · linear_combination (9/2) * hs
  · rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · have h : Real.sqrt (Real.sqrt 11) ^ 4 = 11 := by
      rw [show (4:ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (by norm_num)]
    rw [div_pow, mul_pow, h]; norm_num
