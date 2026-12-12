import OMAStatements.S_mo_431967

theorem OMA.solution : type_of% @OMA.S_mo_431967.main := by
  intro f hf hnn x hx
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact (continuous_const.mul hf).intervalIntegrable 0 1
  · exact (hf.mul (by fun_prop)).intervalIntegrable 0 1
  · intro t ht
    have h1 : Real.exp 1 ≤ Real.exp (Real.exp (x * t)) :=
      Real.exp_le_exp.2 (Real.one_le_exp (mul_nonneg hx ht.1))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h1 (hnn t ht)
