import OMAStatements.S_arxiv_2610_02064

open InnerProductSpace Filter

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_02064.main := by
  intro H _ _ _ _ _ b
  have hnorm_sum : ∀ (a : ℕ → ℝ) (s : Finset ℕ),
      ‖∑ i ∈ s, a i • b i‖ ^ 2 = ∑ i ∈ s, a i ^ 2 := by
    intro a s
    rw [← real_inner_self_eq_norm_sq, inner_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [sum_inner]
    rw [Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        b.orthonormal.1 i, one_pow, mul_one, sq]
    · intro j _ hji
      rw [real_inner_smul_left, real_inner_smul_right, b.orthonormal.2 hji, mul_zero, mul_zero]
    · intro hni; exact (hni hi).elim
  have hsum_iff : ∀ a : ℕ → ℝ,
      Summable (fun i => a i • toDual ℝ H (b i)) ↔ Summable (fun i => a i ^ 2) := by
    intro a
    have hdual_iff : Summable (fun i => a i • toDual ℝ H (b i)) ↔ Summable (fun i => a i • b i) := by
      constructor
      · intro h
        have h1 := h.hasSum.map (toDual ℝ H).symm.toLinearEquiv.toAddEquiv.toAddMonoidHom (toDual ℝ H).symm.continuous
        exact ⟨_, by simpa [Function.comp_def, map_smul, LinearIsometryEquiv.symm_apply_apply] using h1⟩
      · intro h
        have h1 := h.hasSum.map (toDual ℝ H).toLinearEquiv.toAddEquiv.toAddMonoidHom (toDual ℝ H).continuous
        exact ⟨_, by simpa [Function.comp_def, map_smul] using h1⟩
    rw [hdual_iff]
    constructor
    · intro h
      have hcoeff : ∀ k : ℕ, b.repr (∑' i, a i • b i) k = a k := by
        intro k
        have heval : Continuous (fun v : H => inner ℝ (b k) v) :=
          continuous_const.inner continuous_id
        have hlim := (heval.tendsto _).comp h.hasSum
        have hconst : ∀ᶠ s : Finset ℕ in atTop, inner ℝ (b k) (∑ i ∈ s, a i • b i) = a k := by
          filter_upwards [Filter.eventually_ge_atTop {k}] with s hs
          rw [inner_sum, Finset.sum_eq_single k]
          · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one]
          · intro j _ hjk
            rw [real_inner_smul_right, b.orthonormal.2 hjk.symm, mul_zero]
          · intro hnk; exact (hnk (hs (Finset.mem_singleton_self k))).elim
        have heq := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm))
        rw [b.repr_apply_apply]
        exact heq
      have hmem := ((b.repr (∑' i, a i • b i)).2).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      convert hmem using 1
      funext k
      rw [hcoeff k]
      simp [Real.norm_eq_abs]
    · intro h
      rw [summable_iff_cauchySeq_finset] at h ⊢
      rw [Metric.cauchySeq_iff] at h ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := h (ε ^ 2 / 2) (by positivity)
      refine ⟨N, fun s hs t ht => ?_⟩
      classical
      have hdiff_eq : (∑ i ∈ s, a i • b i) - (∑ i ∈ t, a i • b i) =
          (∑ i ∈ s \ t, a i • b i) - (∑ i ∈ t \ s, a i • b i) := by
        have hs1 : ∑ i ∈ s, a i • b i = (∑ i ∈ s ∩ t, a i • b i) + (∑ i ∈ s \ t, a i • b i) := by
          rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
          congr 1; ext x; simp; tauto
        have ht1 : ∑ i ∈ t, a i • b i = (∑ i ∈ s ∩ t, a i • b i) + (∑ i ∈ t \ s, a i • b i) := by
          rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1)]
          congr 1; ext x; simp; tauto
        rw [hs1, ht1]; abel
      have h1 : ‖∑ i ∈ s \ t, a i • b i‖ ^ 2 < ε ^ 2 / 2 := by
        rw [hnorm_sum]
        have hsub : ∑ i ∈ s \ t, a i ^ 2 = (∑ i ∈ s ∪ t, a i ^ 2) - (∑ i ∈ t, a i ^ 2) := by
          have : ∑ i ∈ s ∪ t, a i ^ 2 = (∑ i ∈ t, a i ^ 2) + (∑ i ∈ s \ t, a i ^ 2) := by
            rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union, Finset.union_comm]
          linarith
        have hle := hN (s ∪ t) (ht.trans Finset.subset_union_right) t ht
        rw [Real.dist_eq, ← hsub, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hle
        exact hle
      have h2 : ‖∑ i ∈ t \ s, a i • b i‖ ^ 2 < ε ^ 2 / 2 := by
        rw [hnorm_sum]
        have hsub : ∑ i ∈ t \ s, a i ^ 2 = (∑ i ∈ s ∪ t, a i ^ 2) - (∑ i ∈ s, a i ^ 2) := by
          have : ∑ i ∈ s ∪ t, a i ^ 2 = (∑ i ∈ s, a i ^ 2) + (∑ i ∈ t \ s, a i ^ 2) := by
            rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
          linarith
        have hle := hN (s ∪ t) (hs.trans Finset.subset_union_left) s hs
        rw [Real.dist_eq, ← hsub, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hle
        exact hle
      have horth : inner ℝ (∑ i ∈ s \ t, a i • b i) (∑ i ∈ t \ s, a i • b i) = 0 := by
        rw [sum_inner]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [inner_sum]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hij : i ≠ j := fun heq => (Finset.mem_sdiff.mp hi).2 (heq ▸ (Finset.mem_sdiff.mp hj).1)
        rw [real_inner_smul_left, real_inner_smul_right, b.orthonormal.2 hij, mul_zero, mul_zero]
      have hsq_dist : dist (∑ i ∈ s, a i • b i) (∑ i ∈ t, a i • b i) ^ 2 < ε ^ 2 := by
        rw [dist_eq_norm, hdiff_eq, norm_sub_sq_real, horth]
        linarith
      nlinarith [dist_nonneg (x := ∑ i ∈ s, a i • b i) (y := ∑ i ∈ t, a i • b i)]
  constructor
  · classical
    let A : Set (ℕ → ℝ) := {a | Summable (fun i => a i ^ 2)}
    have hA_eq : A = ⋃ M : ℕ, ⋂ N : ℕ, {a : ℕ → ℝ | ∑ i ∈ Finset.range N, a i ^ 2 ≤ (M : ℝ)} := by
      ext a
      simp only [A, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter]
      constructor
      · intro h
        obtain ⟨M, hM⟩ := exists_nat_ge (∑' i, a i ^ 2)
        refine ⟨M, fun N => (h.sum_le_tsum (Finset.range N) (fun _ _ => sq_nonneg _)).trans hM⟩
      · rintro ⟨M, hM⟩
        exact summable_of_sum_range_le (fun _ => sq_nonneg _) hM
    have hA_meas : MeasurableSet A := by
      rw [hA_eq]
      refine MeasurableSet.iUnion fun M => MeasurableSet.iInter fun N => ?_
      have hcont : Continuous (fun a : ℕ → ℝ => ∑ i ∈ Finset.range N, a i ^ 2) :=
        continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2
      exact (isClosed_le hcont continuous_const).measurableSet
    let F : ℕ → (ℕ → ℝ) → StrongDual ℝ H := fun N a =>
      if a ∈ A then ∑ i ∈ Finset.range N, a i • toDual ℝ H (b i) else 0
    have hF_meas : ∀ N, Measurable (F N) := fun N => by
      have hcont : Continuous (fun a : ℕ → ℝ => ∑ i ∈ Finset.range N, a i • toDual ℝ H (b i)) :=
        continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
      exact hcont.measurable.ite hA_meas measurable_const
    have hF_lim : ∀ a : ℕ → ℝ, Tendsto (fun N => F N a) atTop (nhds (∑' i, a i • toDual ℝ H (b i))) := by
      intro a
      by_cases ha : a ∈ A
      · have hsum : Summable (fun i => a i • toDual ℝ H (b i)) := (hsum_iff a).mpr ha
        simp only [F, if_pos ha]
        exact hsum.hasSum.tendsto_sum_nat
      · have hnsum : ¬ Summable (fun i => a i • toDual ℝ H (b i)) := fun h => ha ((hsum_iff a).mp h)
        simp only [F, if_neg ha, tsum_eq_zero_of_not_summable hnsum]
        exact tendsto_const_nhds
    exact measurable_of_tendsto_metrizable hF_meas (tendsto_pi_nhds.mpr hF_lim)
  · intro φ
    let v : H := (toDual ℝ H).symm φ
    have hphi_eq : ∀ i : ℕ, φ (b i) = inner ℝ (b i) v := fun i => by
      have h1 : toDual ℝ H v = φ := (toDual ℝ H).apply_symm_apply φ
      rw [← h1, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    have hhas : HasSum (fun i : ℕ => φ (b i) • b i) v := by
      simpa only [hphi_eq, ← b.repr_apply_apply] using b.hasSum_repr v
    have hhas2 : HasSum (fun i : ℕ => φ (b i) • toDual ℝ H (b i)) φ := by
      have h1 := hhas.map (toDual ℝ H).toLinearEquiv.toAddEquiv.toAddMonoidHom (toDual ℝ H).continuous
      change HasSum (fun i : ℕ => (toDual ℝ H) (φ (b i) • b i)) ((toDual ℝ H) v) at h1
      rw [(toDual ℝ H).apply_symm_apply φ] at h1
      simpa only [map_smul] using h1
    exact hhas2.tsum_eq
