import OMAStatements.S_mo_478468
open OMA.S_mo_478468
open Set MeasureTheory

lemma mo478_interval_prob : IsProbabilityMeasure (volume : Measure unitInterval) := by
  infer_instance

lemma mo478_interval_null : NullSingletonClass (volume : Measure unitInterval) := by
  constructor
  intro x
  have he : (volume : Measure unitInterval) {x} =
      (volume : Measure ℝ) (Subtype.val '' ({x} : Set unitInterval)) := by
    exact unitInterval.volume_apply
  rw [he, Set.image_singleton]
  exact measure_singleton _

lemma mo478_compact (X : Type*) [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    ∃ K : Set X, IsCompact K ∧ 0 < μ K := by
  have hir : μ.InnerRegular := by infer_instance
  have hp : (0 : ENNReal) < μ univ := by simp
  have hr := hir.innerRegular
  unfold Measure.InnerRegularWRT at hr
  first
  | obtain ⟨K, ha, hb, hc⟩ := hr MeasurableSet.univ hp
    exact ⟨K, by assumption, by assumption⟩
  | obtain ⟨K, ha, hb, hc⟩ := hr MeasurableSet.univ 0 hp
    exact ⟨K, by assumption, by assumption⟩
  | obtain ⟨K, ha, hb, hc⟩ := hr univ MeasurableSet.univ 0 hp
    exact ⟨K, by assumption, by assumption⟩
  | trace_state
    fail

theorem OMA.solution : type_of% @OMA.S_mo_478468.main := by
  classical
  intro X _ _ _ _ I hmeas hempty hdown hunion
  have hdirac (x : X) (hx : ∀ s ∈ I, x ∉ s) :
      ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ s ∈ I, μ s = 0 := by
    refine ⟨Measure.dirac x, inferInstance, ?_⟩
    intro s hs
    rw [Measure.dirac_apply' x (hmeas s hs)]
    simp [hx s hs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    exact hdirac x hx
  · rintro ⟨μ, hμ, hnull⟩
    let := hμ
    obtain ⟨K, hK, hpos⟩ := mo478_compact X μ
    exact ⟨K, hK, fun hKI => (ne_of_gt hpos) (hnull K hKI)⟩
  · rintro ⟨f, hf, hinj, hct⟩
    have hm : Measurable f := hf.measurable
    let := mo478_interval_prob
    let := mo478_interval_null
    refine ⟨Measure.map f volume, ?_, ?_⟩
    · constructor
      rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]
    · intro s hs
      rw [Measure.map_apply hm (hmeas s hs)]
      have hp : (f ⁻¹' s).Countable := by
        have he : f ⁻¹' s = f ⁻¹' (s ∩ range f) := by
          ext x
          simp
        rw [he]
        exact (hct s hs).preimage hinj
      exact hp.measure_zero volume
  · rintro ⟨f, hf, hcofinal⟩
    constructor
    · rintro ⟨μ, hμ, hnull⟩ hu
      letI := hμ
      simpa only [measure_univ, one_ne_zero] using hnull univ hu
    · intro hu
      have hU : (⋃ n, f n) ∈ I := hunion f hf
      have hne : (⋃ n, f n) ≠ univ := fun he => hu (he ▸ hU)
      have hm : ∃ x, x ∉ ⋃ n, f n := by
        by_contra! h
        exact hne (Set.eq_univ_of_forall h)
      obtain ⟨x, hx⟩ := hm
      refine hdirac x ?_
      intro s hs hxs
      obtain ⟨n, hn⟩ := hcofinal s hs
      exact hx (mem_iUnion.mpr ⟨n, hn hxs⟩)
