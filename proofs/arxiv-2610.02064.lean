import OMAStatements.S_arxiv_2610_02064

namespace OMA.P_arxiv_2610_02064

open OMA.S_arxiv_2610_02064 InnerProductSpace Filter Topology
open scoped BigOperators

theorem solution : type_of% @OMA.S_arxiv_2610_02064.main := by
  intro H _ _ _ _ _ b
  -- Orthogonal norm-squared identity for finite sums of a i • b i
  have hnorm_sq : ∀ (a : ℕ → ℝ) (F : Finset ℕ),
      ‖∑ i ∈ F, a i • b i‖ ^ 2 = ∑ i ∈ F, (a i) ^ 2 := by
    intro a F
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum]
    have hterm : ∀ j ∈ F, inner ℝ (a i • b i) (a j • b j) = if j = i then (a i) ^ 2 else 0 := by
      intro j _
      rw [real_inner_smul_left, real_inner_smul_right]
      by_cases hji : j = i
      · subst hji
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one, if_pos rfl, sq]
      · have hij : i ≠ j := Ne.symm hji
        rw [b.orthonormal.2 hij, mul_zero, mul_zero, if_neg hji]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' F i, if_pos hi]
  -- Equivalence: Summable (a i • toDual (b i)) ↔ Summable ((a i)^2)
  have hsumm_iff : ∀ a : ℕ → ℝ,
      Summable (fun i => a i • toDual ℝ H (b i)) ↔ Summable (fun i => (a i) ^ 2) := by
    intro a
    have hdual_iff : Summable (fun i => a i • toDual ℝ H (b i)) ↔ Summable (fun i => a i • b i) := by
      constructor
      · rintro ⟨φ, hφ⟩
        have h1 := ((toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap).hasSum hφ
        exact ⟨_, by simpa [map_smul] using h1⟩
      · rintro ⟨x, hx⟩
        have h1 := ((toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap).hasSum hx
        exact ⟨_, by simpa [map_smul] using h1⟩
    rw [hdual_iff]
    constructor
    · intro h
      obtain ⟨x, hx⟩ := h
      refine summable_of_sum_range_le (c := ‖x‖ ^ 2) (fun i => sq_nonneg (a i)) fun N => ?_
      have hle : ∑ i ∈ Finset.range N, ‖a i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        have hinner : ∀ i : ℕ, inner ℝ (b i) x = a i := by
          intro i
          have hsum := hx.map (innerSL ℝ (b i)) (innerSL ℝ (b i)).continuous
          have hval : (∑' j, inner ℝ (b i) (a j • b j)) = a i := by
            rw [tsum_eq_single i]
            · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
            · intro j hji
              rw [real_inner_smul_right, b.orthonormal.2 hji.symm, mul_zero]
          exact hsum.tsum_eq.symm.trans hval
        have hbes := b.orthonormal.sum_inner_products_le (s := Finset.range N) x
        simpa [hinner] using hbes
      simpa [Real.norm_eq_abs, sq_abs] using hle
    · intro h
      rw [summable_iff_cauchySeq_finset]
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hsq := (summable_iff_vanishing_norm.mp h) (ε ^ 2 / 4) (by positivity)
      obtain ⟨s, hs⟩ := hsq
      refine ⟨s, fun t ht u hu => ?_⟩
      have hdist_s : ∀ w : Finset ℕ, s ⊆ w → dist (∑ i ∈ w, a i • b i) (∑ i ∈ s, a i • b i) < ε / 2 := by
        intro w hsw
        rw [dist_eq_norm, ← Finset.sum_sdiff hsw, add_sub_cancel_right]
        have hdisj : Disjoint (w \ s) s := Finset.sdiff_disjoint
        have hlt : ‖∑ i ∈ w \ s, (a i) ^ 2‖ < ε ^ 2 / 4 := hs (w \ s) hdisj
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (a i))] at hlt
        have hsq_eq := hnorm_sq a (w \ s)
        have hlt2 : ‖∑ i ∈ w \ s, a i • b i‖ ^ 2 < (ε / 2) ^ 2 := by
          rw [hsq_eq]
          linarith
        nlinarith [norm_nonneg (∑ i ∈ w \ s, a i • b i)]
      calc dist (∑ i ∈ t, a i • b i) (∑ i ∈ u, a i • b i)
          ≤ dist (∑ i ∈ t, a i • b i) (∑ i ∈ s, a i • b i) +
            dist (∑ i ∈ s, a i • b i) (∑ i ∈ u, a i • b i) := dist_triangle _ _ _
        _ = dist (∑ i ∈ t, a i • b i) (∑ i ∈ s, a i • b i) +
            dist (∑ i ∈ u, a i • b i) (∑ i ∈ s, a i • b i) := by rw [dist_comm (∑ i ∈ s, _)]
        _ < ε / 2 + ε / 2 := add_lt_add (hdist_s t ht) (hdist_s u hu)
        _ = ε := add_halves ε
  constructor
  · classical
    let S : Set (ℕ → ℝ) := {a | Summable (fun i => (a i) ^ 2)}
    have hS_eq : S = ⋃ M : ℕ, ⋂ N : ℕ, {a : ℕ → ℝ | ∑ i ∈ Finset.range N, (a i) ^ 2 ≤ (M : ℝ)} := by
      ext a
      simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
      constructor
      · intro h
        obtain ⟨M, hM⟩ := exists_nat_ge (∑' i, (a i) ^ 2)
        refine ⟨M, fun N => le_trans (h.sum_le_tsum (Finset.range N) fun i _ => sq_nonneg (a i)) hM⟩
      · rintro ⟨M, hM⟩
        exact summable_of_sum_range_le (fun i => sq_nonneg (a i)) hM
    have hS_meas : MeasurableSet S := by
      rw [hS_eq]
      refine MeasurableSet.iUnion fun M => MeasurableSet.iInter fun N => ?_
      have hcont : Continuous (fun a : ℕ → ℝ => ∑ i ∈ Finset.range N, (a i) ^ 2) :=
        continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
      exact (isClosed_le hcont continuous_const).measurableSet
    let s : ℕ → (ℕ → ℝ) → StrongDual ℝ H :=
      fun N a => ∑ i ∈ Finset.range N, a i • toDual ℝ H (b i)
    let g : ℕ → (ℕ → ℝ) → StrongDual ℝ H :=
      fun N => S.piecewise (s N) (fun _ => 0)
    have hg_meas : ∀ N, Measurable (g N) := by
      intro N
      have hcont : Continuous (s N) :=
        continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
      exact hcont.measurable.piecewise hS_meas measurable_const
    refine measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr fun a => ?_)
    by_cases ha : a ∈ S
    · simp only [g, Set.piecewise_eq_of_mem _ _ _ ha]
      have hsum : Summable (fun i => a i • toDual ℝ H (b i)) := (hsumm_iff a).mpr ha
      exact hsum.hasSum.tendsto_sum_nat
    · simp only [g, Set.piecewise_eq_of_notMem _ _ _ ha]
      have hnot : ¬ Summable (fun i => a i • toDual ℝ H (b i)) := mt (hsumm_iff a).mp ha
      rw [tsum_eq_zero_of_not_summable hnot]
      exact tendsto_const_nhds
  · intro φ
    let x : H := (toDual ℝ H).symm φ
    have hrepr : HasSum (fun i => b.repr x i • b i) x := b.hasSum_repr x
    have hdual : HasSum (fun i => φ (b i) • toDual ℝ H (b i)) φ := by
      have h1 := (toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap.hasSum hrepr
      have h2 : HasSum (fun i => φ (b i) • toDual ℝ H (b i)) ((toDual ℝ H) x) := by
        refine h1.congr_fun fun i => ?_
        symm
        change (toDual ℝ H) (b.repr x i • b i) = φ (b i) • toDual ℝ H (b i)
        rw [map_smul, b.repr_apply_apply]
        congr 1
        rw [real_inner_comm]
        change (toDual ℝ H x) (b i) = φ (b i)
        simp [x]
      simpa [x] using h2
    exact hdual.tsum_eq

end OMA.P_arxiv_2610_02064

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_02064.main :=
  OMA.P_arxiv_2610_02064.solution
