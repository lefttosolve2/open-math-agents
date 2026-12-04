import OMAStatements.S_arxiv_1911_12994

open scoped NNReal ENNReal
open OMA.S_arxiv_1911_12994

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12994.main := by
  intro M _ J hJ h0
  have hz : ∀ x (t : ℝ≥0), (t : ℝ≥0∞) < firstZero J x → J (x, t) ≠ 0 := by
    intro x t ht hJt
    have : firstZero J x ≤ (t : ℝ≥0∞) := sInf_le ⟨t, hJt, rfl⟩
    exact absurd ht (not_lt.mpr this)
  have hge : ∀ x (T : ℝ≥0), (∀ t : ℝ≥0, t ≤ T → 0 < J (x, t)) → (T : ℝ≥0∞) ≤ firstZero J x := by
    intro x T hT
    apply le_sInf
    rintro _ ⟨t, ht, rfl⟩
    have ht' : J (x, t) = 0 := ht
    by_contra hlt
    push Not at hlt
    have := hT t (by exact_mod_cast hlt.le)
    rw [ht'] at this
    exact lt_irrefl _ this
  have hU : IsOpen {p : M × ℝ≥0 | 0 < J p} := isOpen_lt continuous_const hJ
  have hcont : ∀ x, Continuous fun t : ℝ≥0 => J (x, t) := fun x => hJ.comp (Continuous.prodMk_right x)
  have hpos : ∀ x : M, 0 < firstZero J x := by
    intro x
    have hmem : {t : ℝ≥0 | 0 < J (x, t)} ∈ nhds (0 : ℝ≥0) := by
      apply (hcont x).continuousAt.preimage_mem_nhds
      apply isOpen_Ioi.mem_nhds
      simp [h0]
    have hb := nhds_bot_basis (α := ℝ≥0)
    rw [bot_eq_zero] at hb
    obtain ⟨a, ha, hsub⟩ := hb.mem_iff.mp hmem
    have hT : ∀ t : ℝ≥0, t ≤ a / 2 → 0 < J (x, t) := by
      intro t ht
      apply hsub
      show t < a
      have : a / 2 < a := NNReal.half_lt_self (ne_of_gt ha)
      exact lt_of_le_of_lt ht this
    have := hge x (a / 2) hT
    refine lt_of_lt_of_le ?_ this
    have : (0 : ℝ≥0) < a / 2 := by positivity
    exact_mod_cast this
  have hlsc : LowerSemicontinuous (firstZero J) := by
    intro x y hy
    obtain ⟨T, hyT, hTx⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hy
    have hposT : ∀ t : ℝ≥0, t ≤ T → 0 < J (x, t) := by
      intro t ht
      by_contra hneg
      push Not at hneg
      have hivt := intermediate_value_Icc' (zero_le (a := t)) (hcont x).continuousOn
      have h0mem : (0 : ℝ) ∈ Set.Icc (J (x, t)) (J (x, 0)) := ⟨hneg, by rw [h0]; norm_num⟩
      obtain ⟨s, hs, hs0⟩ := hivt h0mem
      have hsT : (s : ℝ≥0∞) < firstZero J x :=
        lt_of_le_of_lt (by exact_mod_cast hs.2.trans ht) hTx
      exact hz x s hsT hs0
    have hsub : ({x} : Set M) ×ˢ Set.Icc 0 T ⊆ {p : M × ℝ≥0 | 0 < J p} := by
      rintro ⟨x', t⟩ ⟨hx', ht⟩
      rw [Set.mem_singleton_iff] at hx'
      subst hx'
      exact hposT t ht.2
    obtain ⟨u, v, hu, hv, hxu, hTv, huv⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hU hsub
    filter_upwards [hu.mem_nhds (hxu (Set.mem_singleton x))] with x' hx'
    refine lt_of_lt_of_le hyT (hge x' T fun t ht => ?_)
    exact huv ⟨hx', hTv ⟨zero_le (a := t), ht⟩⟩
  refine ⟨hpos, hlsc, ?_⟩
  intro K hK
  by_cases hKe : K.Nonempty
  · obtain ⟨x0, hx0, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn (f := firstZero J) hKe hK (hlsc.lowerSemicontinuousOn K)
    obtain ⟨ε, hε0, hεx⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (hpos x0)
    refine ⟨ε, by exact_mod_cast hε0, fun x hx => ?_⟩
    exact le_trans hεx.le (by simpa using hmin hx)
  · refine ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ hKe⟩
