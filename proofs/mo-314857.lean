import OMAStatements.S_mo_314857

theorem OMA.solution : type_of% @OMA.S_mo_314857.main := by
  intro u hu hhom x
  have hx : ∀ c : ℝ, 0 < c → u x = c • u (c • x) := by
    intro c hc
    rw [hhom c hc x, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hlim : Filter.Tendsto (fun c : ℝ => c • u (c • x)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((0:ℝ) • u 0)) := by
    apply Filter.Tendsto.smul
    · exact Filter.tendsto_id.mono_left nhdsWithin_le_nhds
    · have h1 : Filter.Tendsto (fun c : ℝ => c • x) (nhds 0) (nhds ((0:ℝ) • x)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at h1
      exact hu.tendsto.comp (h1.mono_left nhdsWithin_le_nhds)
  rw [zero_smul] at hlim
  have hev : (fun _ : ℝ => u x) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun c : ℝ => c • u (c • x) := by
    filter_upwards [self_mem_nhdsWithin] with c hc using hx c hc
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hlim
