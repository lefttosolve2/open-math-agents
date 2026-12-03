import OMAStatements.S_mse_4655227

theorem OMA.solution : type_of% @OMA.S_mse_4655227.main := by
  have hpi := Real.pi_pos
  have e1 : Real.pi / 3 = Real.arccos (1/2) := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos] <;> linarith
  have hc : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    have : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
    rw [this, Real.cos_two_mul, Real.cos_pi_div_five]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith [h5]
  have e2 : 2 * Real.pi / 5 = Real.arccos ((Real.sqrt 5 - 1) / 4) := by
    rw [← hc, Real.arccos_cos] <;> linarith
  have hs : Real.sqrt 5 < 7 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 5 := by nlinarith
  have A : Real.pi / 3 < Real.arccos (1/3) := by
    rw [e1]; exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  have B : Real.arccos (1/3) < 2 * Real.pi / 5 := by
    rw [e2]; exact Real.arccos_lt_arccos (by linarith) (by linarith) (by norm_num)
  refine ⟨A, B, ?_⟩
  intro n hn
  have h6 : (n:ℝ) < 6 := by nlinarith
  have h5' : (5:ℝ) < n := by nlinarith
  have : n < 6 := by exact_mod_cast h6
  have : 5 < n := by exact_mod_cast h5'
  omega
