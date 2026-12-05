import OMAStatements.S_arxiv_1911_12994
import Mathlib

open scoped NNReal ENNReal

namespace OMA.Aux1911

open OMA.S_arxiv_1911_12994

/-- Tube lemma: nonvanishing on `{x} × [0, d]` spreads to `U × [0, d]` for an open `U ∋ x`. -/
theorem tube {M : Type*} [TopologicalSpace M] (J : M × ℝ≥0 → ℝ) (hJ : Continuous J)
    (x : M) (d : ℝ≥0) (h : ∀ t ≤ d, J (x, t) ≠ 0) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ t ≤ d, J (y, t) ≠ 0 := by
  have hN : IsOpen {p : M × ℝ≥0 | J p ≠ 0} := isOpen_ne_fun hJ continuous_const
  have hsub : ({x} : Set M) ×ˢ Set.Icc (0 : ℝ≥0) d ⊆ {p : M × ℝ≥0 | J p ≠ 0} := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    have hyx : y = x := hy
    subst hyx
    exact h t ht.2
  obtain ⟨U, V, hU, -, hxU, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hN hsub
  refine ⟨U, hU, hxU rfl, fun y hy t ht => ?_⟩
  exact hUV (Set.mk_mem_prod hy (hV ⟨zero_le, ht⟩))

theorem le_firstZero {M : Type*} (J : M × ℝ≥0 → ℝ) (y : M) (d : ℝ≥0)
    (h : ∀ t ≤ d, J (y, t) ≠ 0) : (d : ℝ≥0∞) ≤ firstZero J y := by
  unfold firstZero
  refine le_sInf ?_
  rintro _ ⟨t, ht, rfl⟩
  have hdt : d < t := by
    by_contra hlt
    exact h t (not_lt.mp hlt) ht
  exact ENNReal.coe_le_coe.mpr hdt.le

theorem ne_of_lt_firstZero {M : Type*} (J : M × ℝ≥0 → ℝ) (x : M) (c : ℝ≥0)
    (h : (c : ℝ≥0∞) < firstZero J x) : ∀ t ≤ c, J (x, t) ≠ 0 := by
  intro t ht h0
  have h1 : firstZero J x ≤ (t : ℝ≥0∞) := sInf_le ⟨t, h0, rfl⟩
  have h2 : (t : ℝ≥0∞) ≤ c := ENNReal.coe_le_coe.mpr ht
  exact absurd h (not_lt.mpr (h1.trans h2))

theorem exists_pos {M : Type*} [TopologicalSpace M] (J : M × ℝ≥0 → ℝ) (hJ : Continuous J)
    (h0 : ∀ x, J (x, 0) = 1) (x : M) : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ t ≤ δ, J (x, t) ≠ 0 := by
  have hc : Continuous fun t : ℝ≥0 => J (x, t) :=
    hJ.comp (Continuous.prodMk continuous_const continuous_id)
  have hS : IsOpen {t : ℝ≥0 | J (x, t) ≠ 0} := isOpen_ne_fun hc continuous_const
  have hmem : {t : ℝ≥0 | J (x, t) ≠ 0} ∈ nhds (0 : ℝ≥0) :=
    hS.mem_nhds (by simp [h0 x])
  obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds hmem ⟨1, zero_lt_one⟩
  refine ⟨u / 2, half_pos hu, fun t ht => ?_⟩
  exact hsub ⟨zero_le, lt_of_le_of_lt ht (NNReal.half_lt_self hu.ne')⟩

end OMA.Aux1911

open OMA.S_arxiv_1911_12994
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12994.main := by
  intro M _ J hJ h0
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨δ, hδ, h⟩ := OMA.Aux1911.exists_pos J hJ h0 x
    exact lt_of_lt_of_le (ENNReal.coe_pos.mpr hδ) (OMA.Aux1911.le_firstZero J x δ h)
  · intro x y hy
    have hy' : y < firstZero J x := hy
    obtain ⟨d, hyd, hd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hy'
    obtain ⟨U, hU, hxU, hUd⟩ :=
      OMA.Aux1911.tube J hJ x d (OMA.Aux1911.ne_of_lt_firstZero J x d hd)
    filter_upwards [hU.mem_nhds hxU] with x' hx'
    exact lt_of_lt_of_le hyd (OMA.Aux1911.le_firstZero J x' d (hUd x' hx'))
  · intro K hK
    have key : ∀ x : M, ∃ δ : ℝ≥0, ∃ U : Set M, 0 < δ ∧ IsOpen U ∧ x ∈ U ∧
        ∀ y ∈ U, (δ : ℝ≥0∞) ≤ firstZero J y := by
      intro x
      obtain ⟨δ, hδ, h⟩ := OMA.Aux1911.exists_pos J hJ h0 x
      obtain ⟨U, hU, hxU, hUd⟩ := OMA.Aux1911.tube J hJ x δ h
      exact ⟨δ, U, hδ, hU, hxU, fun y hy => OMA.Aux1911.le_firstZero J y δ (hUd y hy)⟩
    choose δ U hδ hUo hxU hUle using key
    obtain ⟨s, -, hcover⟩ :=
      hK.elim_nhds_subcover U (fun x _ => (hUo x).mem_nhds (hxU x))
    by_cases hs : s.Nonempty
    · refine ⟨s.inf' hs δ, ?_, ?_⟩
      · exact (Finset.lt_inf'_iff hs).mpr (fun i _ => hδ i)
      · intro y hy
        obtain ⟨i, his, hyi⟩ := Set.mem_iUnion₂.mp (hcover hy)
        exact le_trans (ENNReal.coe_le_coe.mpr (Finset.inf'_le δ his)) (hUle i y hyi)
    · refine ⟨1, zero_lt_one, fun y hy => ?_⟩
      rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simpa using hcover hy
