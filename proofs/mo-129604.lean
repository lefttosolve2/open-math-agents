import OMAStatements.S_mo_129604

open Set TopologicalSpace OMA.S_mo_129604

private theorem not_t2_cofinite : ¬ T2Space (CofiniteTopology ℝ) := by
  intro h
  obtain ⟨U, V, hU, hV, h0, h1, hd⟩ :=
    t2_separation (x := CofiniteTopology.of (0 : ℝ)) (y := CofiniteTopology.of 1)
      (by exact fun he => zero_ne_one (CofiniteTopology.of.injective he))
  have hUc := (CofiniteTopology.isOpen_iff'.mp hU).resolve_left
    (fun e => by simp [e] at h0)
  have hVc := (CofiniteTopology.isOpen_iff'.mp hV).resolve_left
    (fun e => by simp [e] at h1)
  have hu : (Set.univ : Set (CofiniteTopology ℝ)).Finite := by
    rw [← Set.compl_empty, ← Set.disjoint_iff_inter_eq_empty.mp hd, Set.compl_inter]
    exact hUc.union hVc
  exact Set.infinite_univ hu

theorem OMA.solution : type_of% @OMA.S_mo_129604.main := by
  intro B _
  have hf : @Continuous ℝ (CofiniteTopology ℝ) (michaelTopology B) _
      CofiniteTopology.of := by
    let usual : TopologicalSpace ℝ := inferInstance
    have hc : @Continuous ℝ (CofiniteTopology ℝ) usual _ CofiniteTopology.of :=
      CofiniteTopology.continuous_of
    refine continuous_def.mpr fun U hU => ?_
    exact (show michaelTopology B ≤ usual from inf_le_left) _ (hc.isOpen_preimage U hU)
  refine ⟨CofiniteTopology ℝ, inferInstance, CofiniteTopology.of, hf,
    CofiniteTopology.of.bijective, ?_⟩
  intro m hm hmetric
  have hT2 : @T2Space (CofiniteTopology ℝ) m := by
    let _ := hmetric
    infer_instance
  exact not_t2_cofinite (t2Space_antitone hm hT2)
