import OMAStatements.S_mo_314857
open OMA.S_mo_314857 Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_314857.main := by
  intro u hu h x
  have hc : ContinuousAt (fun t : ℝ => u (t • x)) 0 := by
    have htx : ContinuousAt (fun t : ℝ => t • x) 0 := continuousAt_id.smul continuousAt_const
    have hu' : ContinuousAt u ((0:ℝ) • x) := by simpa using hu
    exact ContinuousAt.comp' (f := fun t : ℝ => t • x) (x := (0:ℝ)) hu' htx
  have hg : ContinuousAt (fun t : ℝ => t • u (t • x)) 0 := continuousAt_id.smul hc
  have hlim : Tendsto (fun t : ℝ => t • u (t • x)) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => t • u (t • x)) (𝓝[>] (0:ℝ)) (𝓝 ((0:ℝ) • u ((0:ℝ) • x))) :=
      hg.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hh
  have heq : (fun _ : ℝ => u x) =ᶠ[𝓝[>] 0] (fun t => t • u (t • x)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [h t ht x, smul_smul, mul_inv_cancel₀ (ne_of_gt ht), one_smul]
  exact tendsto_nhds_unique tendsto_const_nhds (hlim.congr' heq.symm)