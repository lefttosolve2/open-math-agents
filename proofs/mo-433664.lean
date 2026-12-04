import OMAStatements.S_mo_433664

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_433664.main := by
  have hc : ContinuousAt (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) 0 := by
    fun_prop
  have hz : Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hl : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 := by
    have h0 : Set.Iio (1 : ℝ) ∈ 𝓝 (0 : ℝ) := isOpen_Iio.mem_nhds (by simp)
    exact nhdsWithin_le_nhds h0
  have hp : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < Real.pi * Real.sqrt (t * (1 - t)) := by
    filter_upwards [self_mem_nhdsWithin, hl] with t ht ht1
    exact mul_pos Real.pi_pos (Real.sqrt_pos.2 (mul_pos ht (by linarith)))
  have hi : Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t)))
      (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz, hp⟩
  simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hi