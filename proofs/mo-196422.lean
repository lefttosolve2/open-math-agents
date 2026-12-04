import OMAStatements.S_mo_196422
open OMA.S_mo_196422
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_196422.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g
    funext x
    simp [P, X]
  · intro s t g
    funext x
    simp [P, X, add_assoc]
  · intro t g
    have hc : Continuous (fun x : ℝ => x + t) := continuous_id.add continuous_const
    refine ⟨g.continuous.comp hc, ?_⟩
    have hg : Tendsto g (cocompact ℝ) (𝓝 0) := zero_at_infty g
    have ht : Tendsto (fun x : ℝ => x + t) (cocompact ℝ) (cocompact ℝ) := by
      rw [Filter.tendsto_def]
      intro s hs
      obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp hs
      have hK' : IsCompact ((fun x : ℝ => x - t) '' K) :=
        hK.image (continuous_id.sub continuous_const)
      refine mem_of_superset hK'.compl_mem_cocompact ?_
      intro x hx
      apply hKs
      intro hxK
      exact hx ⟨x + t, hxK, add_sub_cancel_right x t⟩
    exact hg.comp ht
  · intro g ε hε
    have hu : UniformContinuous g := ZeroAtInftyContinuousMap.uniformContinuous g
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp hu ε hε
    refine ⟨δ, hδ, ?_⟩
    intro t ht x
    apply h
    change dist (x + t) x < δ
    rw [Real.dist_eq]
    simpa [abs_of_nonneg ht.1] using ht.2
  · let f : ℝ → ℝ := fun x => max (1 - |x - 1|) 0
    have hf : Continuous f :=
      (continuous_const.sub ((continuous_id.sub continuous_const).abs)).max continuous_const
    have hfc : HasCompactSupport f := by
      apply isCompact_Icc (a := (0 : ℝ)) (b := 2) |>.of_isClosed_subset isClosed_closure
      apply closure_minimal _ isClosed_Icc
      intro x hx
      change f x ≠ 0 at hx
      change x ∈ Set.Icc (0 : ℝ) 2
      have hh : 0 < 1 - |x - 1| := by
        by_contra! hh
        exact hx (max_eq_right hh)
      have := abs_lt.mp (show |x - 1| < 1 by linarith)
      constructor <;> linarith
    refine ⟨f, hf, hfc, ?_⟩
    intro hk
    have hk0 : killed 1 f 0 = 0 := by
      apply if_pos
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [X]⟩
    have he : killed 1 f =ᶠ[𝓝[>] (0 : ℝ)] (fun x => f (x + 1)) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : 0 < x := hx
      change (if ∃ u ∈ Set.Icc (0 : ℝ) 1, X x u = 0 then 0 else P 1 f x) = _
      rw [if_neg]
      · rfl
      · rintro ⟨u, hu, huz⟩
        have : 0 ≤ u := hu.1
        dsimp [X] at huz
        linarith
    have hl : Tendsto (killed 1 f) (𝓝[>] (0 : ℝ)) (𝓝 (killed 1 f 0)) :=
      hk.continuousAt.continuousWithinAt
    have hc' : Continuous (fun x : ℝ => f (x + 1)) :=
      hf.comp (continuous_id.add continuous_const)
    have hr' : Tendsto (fun x : ℝ => f (x + 1)) (𝓝[>] (0 : ℝ)) (𝓝 (f (0 + 1))) :=
      hc'.continuousAt.continuousWithinAt
    have hr : Tendsto (killed 1 f) (𝓝[>] (0 : ℝ)) (𝓝 (f (0 + 1))) :=
      hr'.congr' he.symm
    have heq := tendsto_nhds_unique hl hr
    rw [hk0] at heq
    norm_num [f] at heq
