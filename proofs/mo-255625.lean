import OMAStatements.S_mo_255625

open MeasureTheory Filter Set OMA.S_mo_255625
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_255625.main := by
  intro d e p g B hp hpi _ hdom hg hm hB hfront
  let f (t : Space d) (y : Space e) := B.indicator p (t, y)
  have hpm (t : Space d) : Continuous (fun y : Space e => p (t, y)) :=
    hp.comp (continuous_const.prodMk continuous_id)
  have hfm (t : Space d) : Measurable (f t) :=
    (hp.measurable.indicator hB).comp (measurable_const.prodMk measurable_id)
  have hfb (t : Space d) (y : Space e) : 0 ≤ f t y ∧ f t y ≤ p (t, y) := by
    by_cases h : (t, y) ∈ B
    · simpa [f, h] using (show 0 ≤ p (t, y) ∧ p (t, y) ≤ p (t, y) from
        ⟨(hdom t y).1, le_rfl⟩)
    · simp [f, h, (hdom t y).1]
  have hfi (t : Space d) : Integrable (f t) :=
    hg.mono' (hfm t).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (hfb t y).1]
      exact (hfb t y).2.trans (hdom t y).2)
  have hpi' (t : Space d) : Integrable (fun y : Space e => p (t, y)) :=
    hg.mono' (hpm t).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (hdom t y).1]
      exact (hdom t y).2)
  have hcM : Continuous (marginal p) := by
    refine continuous_of_dominated (fun t => (hpm t).aestronglyMeasurable) ?_ hg ?_
    · intro t
      exact ae_of_all _ fun y => by rw [Real.norm_of_nonneg (hdom t y).1]; exact (hdom t y).2
    · exact ae_of_all _ fun y => hp.comp (continuous_id.prodMk continuous_const)
  let N (t : Space d) := ∫ y, f t y
  have hcN : Continuous N := by
    apply continuous_iff_continuousAt.mpr
    intro t
    refine continuousAt_of_dominated (.of_forall fun s => (hfm s).aestronglyMeasurable) ?_ hg ?_
    · exact .of_forall fun s => ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (hfb s y).1]
        exact (hfb s y).2.trans (hdom s y).2
    · filter_upwards [hfront t] with y hy
      have hpair : Continuous (fun s : Space d => (s, y)) :=
        continuous_id.prodMk continuous_const
      by_cases hty : (t, y) ∈ B
      · have hi : (t, y) ∈ interior B := by
          by_contra hn
          exact hy ⟨subset_closure hty, hn⟩
        have he' : ∀ᶠ s in 𝓝 t, (s, y) ∈ interior B :=
          (hpair.tendsto t).eventually (isOpen_interior.mem_nhds hi)
        have he : ∀ᶠ s in 𝓝 t, (s, y) ∈ B := he'.mono (fun _ h => interior_subset h)
        apply (hp.comp hpair).continuousAt.congr
        exact he.mono fun s hs => (indicator_of_mem hs p).symm
      · have hi : (t, y) ∈ interior Bᶜ := by
          rw [interior_compl]
          intro hc
          exact hy ⟨hc, fun hh => hty (interior_subset hh)⟩
        have he' : ∀ᶠ s in 𝓝 t, (s, y) ∈ interior Bᶜ :=
          (hpair.tendsto t).eventually (isOpen_interior.mem_nhds hi)
        have he : ∀ᶠ s in 𝓝 t, (s, y) ∉ B := he'.mono (fun _ h => interior_subset h)
        apply continuousAt_const.congr
        exact he.mono fun s hs => (indicator_of_notMem hs p).symm
  let q (t : Space d) := N t / marginal p t
  refine ⟨q, hcN.div hcM (fun t => (hm t).ne'), ?_, ?_⟩
  · intro t
    refine ⟨div_nonneg (integral_nonneg (fun y => (hfb t y).1)) (hm t).le,
      (div_le_one (hm t)).mpr ?_⟩
    exact integral_mono (hfi t) (hpi' t) (fun y => (hfb t y).2)
  · intro S hS
    have he (t : Space d) : q t * marginal p t = N t := by
      exact div_mul_cancel₀ _ (hm t).ne'
    simp_rw [he]
    have hprod := hS.prod (MeasurableSet.univ : MeasurableSet (univ : Set (Space e)))
    rw [← integral_indicator (hprod.inter hB)]
    rw [integral_prod _ (hpi.indicator (hprod.inter hB)), ← integral_indicator hS]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    by_cases ht : t ∈ S
    · rw [indicator_of_mem ht]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        have hmem : (t, y) ∈ (S ×ˢ (univ : Set (Space e))) ∩ B ↔ (t, y) ∈ B := by
          change (t ∈ S ∧ y ∈ univ) ∧ (t, y) ∈ B ↔ (t, y) ∈ B
          simp [ht]
        change B.indicator p (t, y) = ((S ×ˢ (univ : Set (Space e))) ∩ B).indicator p (t, y)
        by_cases hy : (t, y) ∈ B
        · rw [indicator_of_mem hy, indicator_of_mem (hmem.mpr hy)]
        · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy (hmem.mp h))]
    · rw [indicator_of_notMem ht]
      have hmem (y : Space e) : (t, y) ∉ (S ×ˢ (univ : Set (Space e))) ∩ B :=
        fun hy => ht hy.1.1
      simp [Set.indicator, hmem]
