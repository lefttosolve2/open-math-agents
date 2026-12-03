import OMAStatements.S_arxiv_1911_12994

open OMA.S_arxiv_1911_12994 Set Filter
open scoped ENNReal NNReal Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12994.main := by
  intro M _ J hJ h0
  let N : Set (M × ℝ≥0) := {p | J p ≠ 0}
  have hN : IsOpen N := isOpen_compl_singleton.preimage hJ
  have hbound (x : M) (r : ℝ≥0) (h : ∀ t ≤ r, J (x,t) ≠ 0) :
      (r : ℝ≥0∞) ≤ firstZero J x := by
    apply le_sInf
    rintro _ ⟨t,ht,rfl⟩
    apply ENNReal.coe_le_coe.mpr
    exact (lt_of_not_ge (fun hh => h t hh ht)).le
  have hui (K : Set M) (hK : IsCompact K) : ∃ ε : ℝ≥0, 0 < ε ∧
      ∀ x ∈ K, (ε : ℝ≥0∞) ≤ firstZero J x := by
    have hprod : K ×ˢ ({0} : Set ℝ≥0) ⊆ N := by
      rintro ⟨x,t⟩ ⟨hx,ht⟩
      have ht' : t = 0 := ht
      change J (x,t) ≠ 0
      rw [ht', h0]
      exact one_ne_zero
    obtain ⟨U,V,hU,hV,hKU,h0V,hUV⟩ := generalized_tube_lemma hK isCompact_singleton hN hprod
    obtain ⟨δ,hδ,hV'⟩ := Metric.isOpen_iff.mp hV 0 (h0V rfl)
    let ε := Real.toNNReal (δ/2)
    have he : (ε : ℝ) = δ/2 := Real.coe_toNNReal _ (by positivity)
    refine ⟨ε, by exact_mod_cast (show 0 < (ε : ℝ) by rw [he]; positivity), ?_⟩
    intro x hx
    apply hbound
    intro t ht
    have ht' : t ∈ Metric.ball (0 : ℝ≥0) δ := by
      change |(t : ℝ) - 0| < δ
      simp only [sub_zero, abs_of_nonneg (show 0 ≤ (t : ℝ) from t.2)]
      exact (show (t : ℝ) ≤ (ε : ℝ) from ht).trans_lt (by rw [he]; linarith)
    exact hUV ⟨hKU hx,hV' ht'⟩
  refine ⟨?_, ?_, hui⟩
  · intro x
    obtain ⟨ε,hε,h⟩ := hui {x} isCompact_singleton
    exact (show 0 < (ε : ℝ≥0∞) by exact_mod_cast hε).trans_le (h x rfl)
  · intro x a ha
    obtain ⟨b,hab,hbx⟩ := exists_between ha
    have hb₀ := ENNReal.coe_toNNReal (ne_top_of_lt hbx)
    let r := b.toNNReal
    have hb : (r : ℝ≥0∞) = b := hb₀
    have hr : IsCompact (Iic r) := by
      have he : Icc (0 : ℝ≥0) r = Iic r := by ext t; simp
      exact he ▸ isCompact_Icc
    have hxr : ({x} : Set M) ×ˢ Iic r ⊆ N := by
      rintro ⟨y,t⟩ ⟨hy,ht⟩ hz
      have hy' : y = x := hy
      subst y
      have hh : firstZero J x ≤ (t : ℝ≥0∞) :=
        sInf_le (mem_image_of_mem _ hz)
      exact hbx.not_ge (hh.trans ((ENNReal.coe_le_coe.mpr ht).trans_eq hb))
    obtain ⟨U,V,hU,hV,hxU,hrV,hUV⟩ := generalized_tube_lemma isCompact_singleton hr hN hxr
    filter_upwards [hU.mem_nhds (hxU rfl)] with y hy
    exact hab.trans_le (hb ▸ hbound y r (fun t ht => hUV ⟨hy,hrV ht⟩))
