import OMAStatements.S_mo_321885

-- Problem: mo-321885 (statement written in this run, statements/mo-321885.lean)
-- Credit: @julianibarz

open Set MeasureTheory Topology
open scoped ENNReal
open OMA.S_mo_321885

namespace OMA.BakerMap

theorem intervalOpenPos : (volume : Measure unitInterval).IsOpenPosMeasure := by
  constructor
  intro U ho hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho x hx
  let a : unitInterval :=
    ⟨max 0 ((x : ℝ) - r / 2), le_max_left _ _,
      max_le (by norm_num) (by linarith [x.property.2])⟩
  let b : unitInterval :=
    ⟨min 1 ((x : ℝ) + r / 2), le_min (by norm_num) (by linarith [x.property.1]),
      min_le_left _ _⟩
  have hab : (a : ℝ) < (b : ℝ) := by
    change max 0 ((x : ℝ) - r / 2) < min 1 ((x : ℝ) + r / 2)
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    constructor
    · constructor <;> linarith [x.property.1]
    · constructor <;> linarith [x.property.2]
  have hsub : Ioo a b ⊆ U := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have h₁ : (x : ℝ) - r / 2 < (y : ℝ) :=
      (le_max_right _ _).trans_lt hy.1
    have hyb : (y : ℝ) < (b : ℝ) := hy.2
    have h₂ : (y : ℝ) < (x : ℝ) + r / 2 :=
      hyb.trans_le (min_le_right _ _)
    constructor <;> linarith
  have hpos : 0 < volume (Ioo a b) := by
    rw [unitInterval.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.mpr hab
  exact (hpos.trans_le (measure_mono hsub)).ne'

-- A countable dense set is null, so outer regularity gives a small open neighborhood.
lemma exists_open_dense_small :
    ∃ D : Set Square, IsOpen D ∧ Dense D ∧ volume D < 1 := by
  have : NullSingletonClass (volume : Measure Square) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  obtain ⟨E, hEc, hEd⟩ := TopologicalSpace.exists_countable_dense Square
  have hE : (volume : Measure Square) E < 1 := by
    rw [hEc.measure_zero volume]
    exact zero_lt_one
  obtain ⟨D, hED, hDo, hDv⟩ := E.exists_isOpen_lt_of_lt 1 hE
  exact ⟨D, hDo, hEd.mono hED, hDv⟩

-- The branch lands almost everywhere in the ambient open subset W of its range.
lemma dense_preimage_of_scaled_embedding
    {B W D : Set Square} {g : Square → Square} (hg : IsEmbedding g)
    (hB : range g = B) (hmap : volume.map g = (2 : ℝ≥0∞) • volume.restrict B)
    (hWo : IsOpen W) (hWB : W ⊆ B) (hnull : volume (B \ W) = 0)
    (hD : Dense D) : Dense (g ⁻¹' D) := by
  have := intervalOpenPos
  have hpre : volume (g ⁻¹' Wᶜ) = 0 := by
    rw [← Measure.map_apply hg.continuous.measurable hWo.measurableSet.compl, hmap,
      Measure.smul_apply, Measure.restrict_apply hWo.measurableSet.compl]
    rw [inter_comm, ← sdiff_eq, hnull, smul_zero]
  refine dense_iff_inter_open.2 fun U hUo hUne => ?_
  obtain ⟨V, hVo, hV⟩ := hg.isInducing.isOpen_iff.mp hUo
  have hVW : (V ∩ W).Nonempty := by
    by_contra h
    have hsub : U ⊆ g ⁻¹' Wᶜ := by
      intro x hx hxW
      have hxV : x ∈ g ⁻¹' V := hV.symm ▸ hx
      exact h ⟨g x, hxV, hxW⟩
    exact hUo.measure_ne_zero volume hUne (measure_mono_null hsub hpre)
  obtain ⟨y, hyD, hyV, hyW⟩ := hD.exists_mem_open (hVo.inter hWo) hVW
  have hyB : y ∈ range g := hB.symm ▸ hWB hyW
  obtain ⟨x, rfl⟩ := hyB
  have hxV : x ∈ g ⁻¹' V := hyV
  exact ⟨x, hV ▸ hxV, hyD⟩

lemma split_preserves_density {A D : Set Square} {L R : Square → Square}
    (h : Split A L R) (hD : Dense D) :
    Dense (L ⁻¹' D) ∧ Dense (R ⁻¹' D) := by
  have hRc : IsClosed Aᶜ := by
    rw [← h.rightRange]
    exact (isCompact_range h.rightEmbedding.continuous).isClosed
  have hAo : IsOpen A := by simpa using hRc.isOpen_compl
  have hRarea : volume Aᶜ = 1 / 2 := by
    simpa only [hRc.closure_eq] using h.rightArea
  have hAarea : volume A = 1 / 2 := by
    rw [← compl_compl A, measure_compl hRc.measurableSet (measure_ne_top _ _),
      measure_univ, hRarea]
    exact ENNReal.sub_half ENNReal.one_ne_top
  -- The complement is closed, and the two area conditions make the shared boundary null.
  have hfront : volume (closure A \ A) = 0 := by
    rw [measure_sdiff subset_closure h.measurable.nullMeasurableSet (measure_ne_top _ _),
      h.leftArea, hAarea, tsub_self]
  constructor
  · exact dense_preimage_of_scaled_embedding h.leftEmbedding h.leftRange h.leftScale
      hAo subset_closure hfront hD
  · refine dense_preimage_of_scaled_embedding h.rightEmbedding h.rightRange h.rightScale
      isClosed_closure.isOpen_compl (compl_subset_compl.mpr subset_closure) ?_ hD
    refine measure_mono_null ?_ hfront
    intro x hx
    exact ⟨by simpa only [mem_compl_iff, not_not] using hx.2, hx.1⟩

end OMA.BakerMap

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321885.main) := by
  classical
  have := OMA.BakerMap.intervalOpenPos
  intro h
  obtain ⟨D, hDo, hDd, hDv⟩ := OMA.BakerMap.exists_open_dense_small
  have hK : 0 < volume Dᶜ := by
    rw [measure_compl hDo.measurableSet (measure_ne_top _ _), measure_univ]
    exact tsub_pos_of_lt hDv
  let c : ℝ := (volume Dᶜ).toReal
  have hc : 0 < c := ENNReal.toReal_pos hK.ne' (measure_ne_top _ _)
  let f : Square → ℝ := Dᶜ.indicator (fun _ => c⁻¹)
  have hf : ∫ x, f x = 1 := by
    rw [integral_indicator_const _ hDo.isClosed_compl.measurableSet]
    change c * c⁻¹ = 1
    exact mul_inv_cancel₀ hc.ne'
  have hf0 : ∀ x ∈ D, f x = 0 := by
    intro x hx
    exact indicator_of_notMem (show x ∉ Dᶜ from fun hxc => hxc hx) _
  obtain ⟨A, L, R, hs, hlim⟩ := h f
    ((measurable_const.indicator hDo.isClosed_compl.measurableSet).aemeasurable)
    (fun x => indicator_nonneg (fun _ _ => inv_nonneg.mpr hc.le) x)
    ⟨c⁻¹, fun x => indicator_le_self' (fun _ _ => inv_nonneg.mpr hc.le) x⟩ hf
  have hz (n : ℕ) : ∃ U : Set Square, IsOpen U ∧ Dense U ∧ ∀ x ∈ U, iter L R f n x = 0 := by
    induction n with
    | zero => exact ⟨D, hDo, hDd, hf0⟩
    | succ n ih =>
      obtain ⟨U, hUo, hUd, hUz⟩ := ih
      obtain ⟨hLd, hRd⟩ := OMA.BakerMap.split_preserves_density (hs n) hUd
      have hLo := hUo.preimage (hs n).leftEmbedding.continuous
      have hRo := hUo.preimage (hs n).rightEmbedding.continuous
      refine ⟨(L n ⁻¹' U) ∩ (R n ⁻¹' U), hLo.inter hRo, hLd.inter_of_isOpen_left hRd hLo, ?_⟩
      intro x hx
      simp [iter, hUz _ hx.1, hUz _ hx.2]
  obtain ⟨N, hN⟩ := hlim 1 zero_lt_one
  obtain ⟨U, hUo, hUd, hUz⟩ := hz N
  have hneg := (ae_iff.mp (hN N le_rfl))
  have hn : volume U = 0 := by
    apply measure_mono_null _ hneg
    intro x hx
    simp [hUz x hx]
  exact hUo.measure_ne_zero volume hUd.nonempty hn
