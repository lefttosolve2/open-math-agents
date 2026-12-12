import OMAStatements.S_mo_431967

theorem OMA.solution : type_of% @OMA.S_mo_431967.main := by
  intro f hf hfnn x hx
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) ?_ ?_ ?_
  · exact (continuous_const.mul hf).intervalIntegrable 0 1
  · exact (hf.mul (Real.continuous_exp.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
  · intro t ht
    have hxt : 0 ≤ x * t := mul_nonneg hx ht.1
    have hexp1 : 1 ≤ Real.exp (x * t) := Real.one_le_exp hxt
    have hexp2 : Real.exp 1 ≤ Real.exp (Real.exp (x * t)) := Real.exp_le_exp.mpr hexp1
    have hft : 0 ≤ f t := hfnn t ht
    nlinarith
