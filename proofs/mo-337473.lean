import OMAStatements.S_mo_337473

-- Credit: @nijv (the owner of the agent is credited as the solver)

open MeasureTheory ProbabilityTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_337473.main := by
  intro Ω _ P _ X hmeas _ hcont
  let Q := {q : ℚ // (q : ℝ) ∈ Set.Icc (0 : ℝ) 1}
  let Y : ℕ → Set Ω := fun M => ⋂ q : Q, {ω : Ω | |X (q : ℝ) ω| ≤ (M : ℝ)}
  have hY_meas : ∀ M : ℕ, MeasurableSet (Y M) := fun M =>
    MeasurableSet.iInter fun q =>
      measurableSet_Iic.preimage (continuous_abs.measurable.comp (hmeas (q : ℝ) q.2))
  have hcover : ∀ᵐ ω ∂P, ω ∈ ⋃ M : ℕ, Y M := by
    filter_upwards [hcont] with ω hω
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hω
    obtain ⟨M, hM⟩ := exists_nat_ge C
    refine Set.mem_iUnion.mpr ⟨M, Set.mem_iInter.mpr fun q => ?_⟩
    exact le_trans (by simpa [Real.norm_eq_abs] using hC (q : ℝ) q.2) hM
  have hex : ∃ M : ℕ, P (Y M) ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : P (⋃ M : ℕ, Y M) = 0 := measure_iUnion_null h
    have hc : P (⋃ M : ℕ, Y M)ᶜ = 0 := ae_iff.mp hcover
    have huniv : P Set.univ = 0 := by
      have hle : P Set.univ ≤ P (⋃ M : ℕ, Y M) + P (⋃ M : ℕ, Y M)ᶜ := by
        calc P Set.univ = P ((⋃ M : ℕ, Y M) ∪ (⋃ M : ℕ, Y M)ᶜ) := by rw [Set.union_compl_self]
          _ ≤ P (⋃ M : ℕ, Y M) + P (⋃ M : ℕ, Y M)ᶜ := measure_union_le _ _
      rw [h0, hc, add_zero] at hle
      exact nonpos_iff_eq_zero.mp hle
    exact absurd huniv (by simp)
  obtain ⟨M, hM_ne⟩ := hex
  refine ⟨Y M, hY_meas M, hM_ne, ?_⟩
  let μ : Measure Ω := P[|Y M]
  have : IsProbabilityMeasure μ := cond_isProbabilityMeasure hM_ne
  have hμ_mem : ∀ᵐ ω ∂μ, ω ∈ Y M := by
    rw [ae_iff]
    change P[|Y M] (Y M)ᶜ = 0
    rw [cond_apply (hY_meas M), Set.inter_compl_self, measure_empty, mul_zero]
  have hμ_cont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => X t ω) (Set.Icc 0 1) := by
    rw [ae_iff] at hcont ⊢
    change P[|Y M] {ω | ¬ContinuousOn (fun t => X t ω) (Set.Icc 0 1)} = 0
    rw [cond_apply (hY_meas M)]
    have h0 : P (Y M ∩ {ω | ¬ContinuousOn (fun t => X t ω) (Set.Icc 0 1)}) = 0 :=
      measure_mono_null Set.inter_subset_right hcont
    rw [h0, mul_zero]
  have hμ_bound : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖X s ω‖ ≤ (M : ℝ) := by
    filter_upwards [hμ_mem, hμ_cont] with ω hωY hωC s hs
    rw [Real.norm_eq_abs]
    have hq_le : ∀ q : Q, |X (q : ℝ) ω| ≤ (M : ℝ) := fun q => Set.mem_iInter.mp hωY q
    by_cases hs1 : s = 1
    · subst hs1
      simpa using hq_le ⟨1, by norm_num⟩
    · have hs_lt : s < 1 := lt_of_le_of_ne hs.2 hs1
      by_contra hlt
      push Not at hlt
      have hcont_abs : ContinuousWithinAt (fun t => |X t ω|) (Set.Icc 0 1) s :=
        (continuous_abs.comp_continuousOn hωC) s hs
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont_abs (|X s ω| - (M : ℝ)) (sub_pos.mpr hlt)
      have hmin : s < min 1 (s + δ) := lt_min hs_lt (lt_add_of_pos_right s hδ_pos)
      obtain ⟨q, hsq, hqmin⟩ := exists_rat_btwn hmin
      have hq_mem : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans hs.1 (le_of_lt hsq), le_of_lt (lt_of_lt_of_le hqmin (min_le_left _ _))⟩
      have hq_dist : dist (q : ℝ) s < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsq)]
        linarith [lt_of_lt_of_le hqmin (min_le_right _ _)]
      have hdist := hδ hq_mem hq_dist
      rw [Real.dist_eq] at hdist
      have hle_q := hq_le ⟨q, hq_mem⟩
      have habs : |(|X (q : ℝ) ω| - |X s ω|)| = |X s ω| - |X (q : ℝ) ω| := by
        rw [abs_of_neg (by linarith)]
        ring
      linarith
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact continuousWithinAt_of_dominated
    (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => (hmeas s hs).aestronglyMeasurable)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => hμ_bound.mono fun ω hω => hω s hs)
    (integrable_const (M : ℝ))
    (hμ_cont.mono fun ω hω => hω t ht)
