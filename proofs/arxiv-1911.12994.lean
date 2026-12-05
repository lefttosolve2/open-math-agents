import OMAStatements.S_arxiv_1911_12994

namespace OMA.P_arxiv_1911_12994

open OMA.S_arxiv_1911_12994 Set Topology
open scoped NNReal ENNReal

theorem solution : type_of% @OMA.S_arxiv_1911_12994.main := by
  intro M _ J hJ hJ0
  have hpos : ∀ x : M, 0 < firstZero J x := by
    intro x
    have hcont : Continuous (fun t : ℝ≥0 => J (x, t)) :=
      hJ.comp (continuous_const.prodMk continuous_id)
    have hopen : IsOpen {t : ℝ≥0 | 0 < J (x, t)} :=
      isOpen_lt continuous_const hcont
    have hmem0 : (0 : ℝ≥0) ∈ {t : ℝ≥0 | 0 < J (x, t)} := by
      simp [hJ0 x]
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 hmem0
    have hδ_nn : (0 : ℝ≥0) < ⟨δ / 2, by linarith⟩ := by
      exact_mod_cast half_pos hδ_pos
    let ε : ℝ≥0 := ⟨δ / 2, by linarith⟩
    have hle : (ε : ℝ≥0∞) ≤ firstZero J x := by
      apply le_sInf
      rintro _ ⟨t, ht0, rfl⟩
      rw [ENNReal.coe_le_coe]
      by_contra hlt
      push Not at hlt
      have hdist : dist t 0 < δ := by
        rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg]
        have hlt' : (t : ℝ) < δ / 2 := by exact_mod_cast hlt
        linarith
      have hgt : 0 < J (x, t) := hball hdist
      rw [ht0] at hgt
      exact lt_irrefl 0 hgt
    exact lt_of_lt_of_le (ENNReal.coe_pos.mpr hδ_nn) hle
  have hlsc : LowerSemicontinuous (firstZero J) := by
    intro x a ha
    -- Choose t₀ : ℝ≥0 with a < t₀ and (t₀ : ℝ≥0∞) < firstZero J x
    have hex_t₀ : ∃ t₀ : ℝ≥0, a < (t₀ : ℝ≥0∞) ∧ (t₀ : ℝ≥0∞) < firstZero J x := by
      obtain ⟨b, hab, hbf⟩ := exists_between ha
      have hb_ne_top : b ≠ ⊤ := ne_top_of_lt hbf
      exact ⟨b.toNNReal, by rwa [ENNReal.coe_toNNReal hb_ne_top],
        by rwa [ENNReal.coe_toNNReal hb_ne_top]⟩
    obtain ⟨t₀, hat₀, ht₀_lt⟩ := hex_t₀
    let W : Set (M × ℝ≥0) := {p | J p ≠ 0}
    have hW_open : IsOpen W := isOpen_ne_fun hJ continuous_const
    have hsub_W : ({x} : Set M) ×ˢ Icc (0 : ℝ≥0) t₀ ⊆ W := by
      rintro ⟨y, t⟩ ⟨hy, _, ht_le⟩
      dsimp only at hy
      rw [Set.mem_singleton_iff.mp hy]
      show J (x, t) ≠ 0
      intro hzero
      have hle : firstZero J x ≤ (t : ℝ≥0∞) := sInf_le ⟨t, hzero, rfl⟩
      have hle' : firstZero J x ≤ (t₀ : ℝ≥0∞) := hle.trans (ENNReal.coe_le_coe.mpr ht_le)
      exact not_lt_of_ge hle' ht₀_lt
    obtain ⟨U, V, hU_open, _, hxU, hIcc_V, hUV_W⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hW_open hsub_W
    filter_upwards [hU_open.mem_nhds (hxU rfl)] with y hyU
    have hy_ge : (t₀ : ℝ≥0∞) ≤ firstZero J y := by
      apply le_sInf
      rintro _ ⟨t, ht0, rfl⟩
      rw [ENNReal.coe_le_coe]
      by_contra hlt
      push Not at hlt
      have ht_icc : t ∈ Icc (0 : ℝ≥0) t₀ := ⟨bot_le, hlt.le⟩
      have hmem : (y, t) ∈ W := hUV_W ⟨hyU, hIcc_V ht_icc⟩
      exact hmem ht0
    exact lt_of_lt_of_le hat₀ hy_ge
  refine ⟨hpos, hlsc, ?_⟩
  intro K hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun _ h => h.elim⟩
  · -- By lower semicontinuity, for each x ∈ K there is ε_x > 0 and open U_x with ε_x < firstZero J on U_x
    have hcov : ∀ x ∈ K, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ᶠ y in 𝓝 x, (ε : ℝ≥0∞) < firstZero J y := by
      intro x _
      obtain ⟨b, hb0, hbf⟩ := exists_between (hpos x)
      have hb_ne_top : b ≠ ⊤ := ne_top_of_lt hbf
      refine ⟨b.toNNReal, ENNReal.toNNReal_pos hb0.ne' hb_ne_top, ?_⟩
      have hev := hlsc x b hbf
      rwa [← ENNReal.coe_toNNReal hb_ne_top] at hev
    choose ε hε_pos hε_ev using hcov
    -- Use compactness of K
    have hopen_cov : ∀ x (hx : x ∈ K), ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
        ∀ y ∈ U, (ε x hx : ℝ≥0∞) < firstZero J y := by
      intro x hx
      obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp (hε_ev x hx)
      exact ⟨U, hU_open, hxU, fun y hy => hU_sub hy⟩
    choose U hU_open hxU hU_bound using hopen_cov
    have hK_sub : K ⊆ ⋃ x : K, U x.1 x.2 := fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, hxU x hx⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => U x.1 x.2)
      (fun x => hU_open x.1 x.2) hK_sub
    have ht_ne : t.Nonempty := by
      obtain ⟨x, hx⟩ := hKne
      have hmem := ht hx
      simp only [mem_iUnion, exists_prop] at hmem
      obtain ⟨y, hyt, _⟩ := hmem
      exact ⟨y, hyt⟩
    let ε₀ : ℝ≥0 := t.inf' ht_ne fun x => ε x.1 x.2
    have hε₀_pos : 0 < ε₀ := by
      rw [Finset.lt_inf'_iff]
      intro x _
      exact hε_pos x.1 x.2
    refine ⟨ε₀, hε₀_pos, fun y hyK => ?_⟩
    have hmem := ht hyK
    simp only [mem_iUnion, exists_prop] at hmem
    obtain ⟨x, hxt, hyU⟩ := hmem
    have hle1 : ε₀ ≤ ε x.1 x.2 := Finset.inf'_le _ hxt
    exact (ENNReal.coe_le_coe.mpr hle1).trans (hU_bound x.1 x.2 y hyU).le

end OMA.P_arxiv_1911_12994

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12994.main :=
  OMA.P_arxiv_1911_12994.solution
