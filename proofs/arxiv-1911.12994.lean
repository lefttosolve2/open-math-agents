import OMAStatements.S_arxiv_1911_12994

open OMA.S_arxiv_1911_12994

namespace OMA.P_arxiv_1911_12994

open scoped NNReal ENNReal Topology

lemma le_firstZero {M : Type*} (J : M × ℝ≥0 → ℝ) (x : M) (c : ℝ≥0)
    (h : ∀ t, t < c → J (x, t) ≠ 0) : (c : ℝ≥0∞) ≤ firstZero J x := by
  unfold firstZero
  apply le_sInf
  rintro _ ⟨t, ht, rfl⟩
  by_contra hlt
  rw [not_le] at hlt
  exact h t (ENNReal.coe_lt_coe.1 hlt) ht

end OMA.P_arxiv_1911_12994

open OMA.P_arxiv_1911_12994 in
open scoped NNReal ENNReal Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12994.main := by
  intro M _ J hJ h0
  have hpos : ∀ x, 0 < firstZero J x := by
    intro x
    have hc : ContinuousAt (fun t : ℝ≥0 => J (x, t)) 0 :=
      (hJ.comp (Continuous.prodMk_right x)).continuousAt
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ≥0), J (x, t) ≠ 0 :=
      hc.eventually_ne (by rw [h0]; exact one_ne_zero)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hle : ((Real.toNNReal δ : ℝ≥0) : ℝ≥0∞) ≤ firstZero J x :=
      le_firstZero J x _ (fun t ht => hball (by
        rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg]
        exact Real.lt_toNNReal_iff_coe_lt.1 ht))
    exact lt_of_lt_of_le (ENNReal.coe_pos.2 (Real.toNNReal_pos.2 hδ)) hle
  have hlsc : LowerSemicontinuous (firstZero J) := by
    intro x y hy
    obtain ⟨c, hyc, hcx⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hy
    have hne : ∀ t ≤ c, J (x, t) ≠ 0 := by
      intro t ht h
      have h1 : firstZero J x ≤ (t : ℝ≥0∞) := sInf_le ⟨t, h, rfl⟩
      exact absurd (lt_of_lt_of_le hcx h1) (not_lt.2 (by exact_mod_cast ht))
    have hopen : IsOpen {q : M × ℝ≥0 | J q ≠ 0} := isOpen_ne_fun hJ continuous_const
    obtain ⟨u, v, hu, hv, hxu, hcv, huv⟩ :=
      generalized_tube_lemma (isCompact_singleton (x := x))
        (isCompact_Icc (a := (0 : ℝ≥0)) (b := c)) hopen (by
          rintro ⟨x', t⟩ ⟨hx', ht⟩
          rw [Set.mem_singleton_iff] at hx'
          change x' = x at hx'
          subst hx'
          exact hne t ht.2)
    filter_upwards [hu.mem_nhds (hxu rfl)] with x' hx'
    exact lt_of_lt_of_le hyc (le_firstZero J x' c
      (fun t ht => huv (Set.mk_mem_prod hx' (hcv ⟨bot_le, ht.le⟩))))
  refine ⟨hpos, hlsc, fun K hK => ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨a, haK, hmin⟩ := (hlsc.lowerSemicontinuousOn K).exists_isMinOn hne hK
    obtain ⟨ε, hε, hεa⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (hpos a)
    exact ⟨ε, by exact_mod_cast hε, fun x hx => hεa.le.trans (isMinOn_iff.1 hmin x hx)⟩
