import OMAStatements.S_arxiv_1911_12994
import Mathlib

/-!
The set where J does not vanish is open. Near time zero J (x, t) = 1 is nonzero, which gives a
positive lower bound for the first zero time at each point. If J (x0, t) is nonzero for all
t ≤ c, the tube lemma applied to the compact set {x0} × [0, c] gives a neighbourhood of x0 on
which the first zero time is at least c: this is lower semicontinuity. A lower semicontinuous
function attains its minimum on a nonempty compact set, which gives the uniform bound.
-/

open scoped NNReal ENNReal in
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12994.main := by
  intro M _ J hJ h1
  have low : ∀ y (c : ℝ≥0), (∀ t : ℝ≥0, J (y, t) = 0 → c ≤ t) →
      (c : ℝ≥0∞) ≤ OMA.S_arxiv_1911_12994.firstZero J y := by
    intro y c h
    apply le_sInf
    rintro _ ⟨t, ht, rfl⟩
    exact ENNReal.coe_le_coe.2 (h t ht)
  have hpos : ∀ x, ∃ c : ℝ≥0, 0 < c ∧ ∀ t ≤ c, J (x, t) ≠ 0 := by
    intro x
    have hs : {t : ℝ≥0 | J (x, t) ≠ 0} ∈ nhds (0 : ℝ≥0) := by
      refine (isOpen_ne_fun (hJ.comp (Continuous.prodMk_right x)) continuous_const).mem_nhds ?_
      show J (x, 0) ≠ 0
      rw [h1 x]
      exact one_ne_zero
    obtain ⟨u, hu0, hu⟩ := exists_Ico_subset_of_mem_nhds hs ⟨1, one_pos⟩
    obtain ⟨c, hc0, hcu⟩ := exists_between hu0
    exact ⟨c, hc0, fun t ht => hu ⟨zero_le, lt_of_le_of_lt ht hcu⟩⟩
  have hlow : ∀ x, ∃ c : ℝ≥0, 0 < c ∧ (c : ℝ≥0∞) ≤ OMA.S_arxiv_1911_12994.firstZero J x := by
    intro x
    obtain ⟨c, hc0, hc⟩ := hpos x
    exact ⟨c, hc0, low x c fun t ht => (not_le.1 fun hle => hc t hle ht).le⟩
  have tube : ∀ x (c : ℝ≥0), (∀ t ≤ c, J (x, t) ≠ 0) →
      ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ t ≤ c, J (y, t) ≠ 0 := by
    intro x c hc
    have hW : IsOpen {p : M × ℝ≥0 | J p ≠ 0} := isOpen_ne_fun hJ continuous_const
    have hsub : ({x} : Set M) ×ˢ Set.Icc (0 : ℝ≥0) c ⊆ {p : M × ℝ≥0 | J p ≠ 0} := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := hp
      have hp' : p = (x, p.2) := Prod.ext (Set.mem_singleton_iff.1 hp1) rfl
      show J p ≠ 0
      rw [hp']
      exact hc _ hp2.2
    obtain ⟨u, v, hu, -, hxu, hcv, huv⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hW hsub
    exact ⟨u, hu, hxu (Set.mem_singleton x),
      fun y hy t ht => huv (Set.mk_mem_prod hy (hcv ⟨zero_le, ht⟩))⟩
  have hlsc : LowerSemicontinuous (OMA.S_arxiv_1911_12994.firstZero J) := by
    refine lowerSemicontinuous_iff_isOpen_preimage.2 fun c => ?_
    refine isOpen_iff_mem_nhds.2 fun x0 hx0 => ?_
    have hc : c < OMA.S_arxiv_1911_12994.firstZero J x0 := hx0
    obtain ⟨c', hcc', hc'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
    have hz : ∀ t ≤ c', J (x0, t) ≠ 0 := by
      intro t ht h0
      have h2 : OMA.S_arxiv_1911_12994.firstZero J x0 ≤ (t : ℝ≥0∞) := sInf_le ⟨t, h0, rfl⟩
      exact absurd (hc'.trans_le h2) (not_lt.2 (ENNReal.coe_le_coe.2 ht))
    obtain ⟨U, hU, hxU, hUJ⟩ := tube x0 c' hz
    exact Filter.mem_of_superset (hU.mem_nhds hxU) fun y hy =>
      hcc'.trans_le (low y c' fun t ht => (not_le.1 fun hle => hUJ y hy t hle ht).le)
  refine ⟨fun x => ?_, hlsc, fun K hK => ?_⟩
  · obtain ⟨c, hc0, hc⟩ := hlow x
    exact (ENNReal.coe_pos.2 hc0).trans_le hc
  · by_cases hne : K.Nonempty
    · obtain ⟨x0, -, hmin⟩ :=
        LowerSemicontinuousOn.exists_isMinOn hne hK (hlsc.lowerSemicontinuousOn K)
      obtain ⟨c, hc0, hc⟩ := hlow x0
      exact ⟨c, hc0, fun x hx => hc.trans (isMinOn_iff.1 hmin x hx)⟩
    · exact ⟨1, one_pos, fun x hx => (hne ⟨x, hx⟩).elim⟩
