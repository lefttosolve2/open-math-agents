import OMAStatements.S_mo_209075

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_209075.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have h_exp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa only [mul_neg, mul_one] using (hasDerivAt_id' t).fun_neg.exp
    have h_deriv : Real.sin t - (Real.sin t - Real.cos t + Real.exp (-t)) / 2 =
        (Real.cos t - (-Real.sin t) + (-Real.exp (-t))) / 2 := by
      ring
    rw [h_deriv]
    exact (((Real.hasDerivAt_sin t).fun_sub (Real.hasDerivAt_cos t)).fun_add h_exp).div_const 2
  · norm_num [Real.sin_zero, Real.cos_zero, Real.exp_zero]
  · intro t
    dsimp only
    rw [Real.sin_periodic t, Real.cos_periodic t]
  · norm_num [Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi]
  · have h : Tendsto (fun t : ℝ => Real.exp (-t) / 2) atTop (𝓝 0) := by
      simpa only [zero_div] using Real.tendsto_exp_neg_atTop_nhds_zero.div_const 2
    apply h.congr
    intro t
    ring
