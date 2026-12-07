import OMAStatements.S_mo_453833

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_453833.main := by
  dsimp only
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let X : ℝ → ℝ := OMA.S_mo_453833.fieldAt 0
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have hX_eq : ∀ ω : ℝ, X ω = ω := fun ω => add_zero ω
  have hev : Measurable OMA.S_mo_453833.eventIndicator :=
    measurable_const.indicator measurableSet_Ioo
  have hcond : ∀ loc : ℝ → ℝ, Measurable loc →
      μ[OMA.S_mo_453833.eventIndicator | OMA.S_mo_453833.observations loc] =
        OMA.S_mo_453833.eventIndicator := by
    intro loc hloc
    rw [show OMA.S_mo_453833.observations loc = (inferInstance : MeasurableSpace ℝ) from
      le_antisymm ((measurable_id.add hloc).prodMk (measurable_id.add measurable_const)).comap_le
        fun s hs => ⟨univ ×ˢ s, MeasurableSet.univ.prod hs, by ext; simp [OMA.S_mo_453833.fieldAt]⟩]
    exact condExp_of_stronglyMeasurable le_rfl hev.stronglyMeasurable
      ((integrable_const (1 : ℝ)).indicator measurableSet_Ioo)
  have hX : Measurable X := measurable_id.add_const 0
  refine ⟨fun ω => continuous_const.add continuous_id, hX, ?_⟩
  let p : ℝ → ℝ → ℝ := fun y ω => if y = ω then 2 else OMA.S_mo_453833.eventIndicator ω
  refine ⟨p, ?_, ?_, ?_⟩
  · exact Measurable.ite (isClosed_eq continuous_fst continuous_snd).measurableSet
      measurable_const (hev.comp measurable_snd)
  · intro y
    rw [hcond (fun _ => y) measurable_const]
    have hne : ∀ᵐ ω ∂μ, ω ≠ y := by
      rw [ae_iff]
      have hset : {ω : ℝ | ¬ ω ≠ y} = {y} := by ext ω; simp
      rw [hset, Measure.restrict_apply (measurableSet_singleton y)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    filter_upwards [hne] with ω hω
    simp [p, Ne.symm hω]
  · intro h
    rw [hcond X hX, Filter.EventuallyEq, ae_iff] at h
    have huniv : {ω : ℝ | ¬ p (X ω) ω = OMA.S_mo_453833.eventIndicator ω} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, p, hX_eq ω, ↓reduceIte]
      unfold OMA.S_mo_453833.eventIndicator
      by_cases hmem : ω ∈ Ioo (0 : ℝ) (1 / 2)
      · rw [Set.indicator_of_mem hmem]; norm_num
      · rw [Set.indicator_of_notMem hmem]; norm_num
    rw [huniv] at h
    simp [Real.volume_Icc] at h
