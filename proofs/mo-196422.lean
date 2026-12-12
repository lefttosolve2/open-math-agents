import OMAStatements.S_mo_196422

open OMA.S_mo_196422 Filter Set Topology
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_196422.main := by
  classical
  refine ⟨fun _ => funext fun _ => by simp [P, X],
    fun _ _ _ => funext fun _ => by simp [P, X, add_assoc], ?_, ?_, ?_⟩
  · intro t g
    exact ⟨g.continuous.comp (continuous_add_const t),
      (zero_at_infty g).comp (Homeomorph.addRight t).isClosedEmbedding.tendsto_cocompact⟩
  · intro g ε hε
    obtain ⟨δ, hδ, hg⟩ := Metric.uniformContinuous_iff.mp
      (ZeroAtInftyContinuousMap.uniformContinuous g) ε hε
    refine ⟨δ, hδ, fun t ht x => hg ?_⟩
    simpa [P, X, Real.dist_eq, abs_of_nonneg ht.1] using ht.2
  · let b : ContDiffBump (1 : ℝ) := ⟨1, 2, zero_lt_one, by norm_num⟩
    let f : ℝ → ℝ := b
    refine ⟨f, b.continuous, b.hasCompactSupport, fun hcont => ?_⟩
    have hzero : killed 1 f 0 = 0 := by
      rw [killed, if_pos ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [X]⟩]
    have heq : killed 1 f =ᶠ[𝓝[>] (0 : ℝ)] (fun x => f (x + 1)) := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
      have hn : ¬ ∃ u ∈ Icc (0 : ℝ) 1, X x u = 0 := by
        rintro ⟨u, hu, h⟩
        exact (add_pos_of_pos_of_nonneg hx hu.1).ne' h
      simp only [killed, if_neg hn]
      rfl
    have hlim := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rw [hzero] at hlim
    have hv : f (0 + 1) = 1 := by
      simpa [f] using b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    have hpos : Tendsto (fun x => f (x + 1)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hf : Continuous (fun x => f (x + 1)) := b.continuous.comp (continuous_add_const 1)
      simpa only [hv] using
        (hf.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact zero_ne_one (tendsto_nhds_unique (hlim.congr' heq) hpos)
