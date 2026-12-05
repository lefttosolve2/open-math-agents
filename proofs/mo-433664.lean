import OMAStatements.S_mo_433664

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_433664.main := by
  have h1 : Tendsto (fun t : ℝ => t * (1 - t)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun t : ℝ => t * (1 - t)) (𝓝 0) (𝓝 (0 * (1 - 0))) :=
        (continuous_id.mul (continuous_const.sub continuous_id)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
      exact mul_pos ht.1 (by linarith [ht.2])
  have h2 : Tendsto (fun t : ℝ => Real.sqrt (t * (1 - t))) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := (Real.continuous_sqrt.tendsto 0).comp (h1.mono_right nhdsWithin_le_nhds)
      simpa [Function.comp_def] using this
    · filter_upwards [h1 self_mem_nhdsWithin] with t ht
      exact Real.sqrt_pos.mpr ht
  have h3 : Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := (h2.mono_right nhdsWithin_le_nhds).const_mul Real.pi
      simpa using this
    · filter_upwards [h2 self_mem_nhdsWithin] with t ht
      exact mul_pos Real.pi_pos ht
  have := tendsto_inv_nhdsGT_zero.comp h3
  simpa [Function.comp_def, one_div] using this
