import OMAStatements.S_mo_431967

-- Problem: mo-431967
-- Credit: @blackhusky777 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_431967.main := by
  intro f hf hnn x hx
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num)
  · exact (continuous_const.mul hf).intervalIntegrable _ _
  · exact (hf.mul (Real.continuous_exp.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  · intro t ht
    have h1 : (1 : ℝ) ≤ Real.exp (x * t) := Real.one_le_exp (mul_nonneg hx ht.1)
    have h2 : Real.exp 1 ≤ Real.exp (Real.exp (x * t)) := Real.exp_le_exp.mpr h1
    have h3 := hnn t ht
    calc Real.exp 1 * f t = f t * Real.exp 1 := mul_comm _ _
      _ ≤ f t * Real.exp (Real.exp (x * t)) := mul_le_mul_of_nonneg_left h2 h3
