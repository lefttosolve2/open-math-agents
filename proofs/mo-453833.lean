import OMAStatements.S_mo_453833

open OMA.S_mo_453833 MeasureTheory Set
theorem OMA.solution : type_of% @OMA.S_mo_453833.main := by
  let μ := volume.restrict (Icc (0:ℝ) 1)
  have hfin : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hμ : μ ≠ 0 := by
    intro he
    have h := congrArg (fun ν : Measure ℝ => ν univ) he
    norm_num [μ] at h
  letI : NeZero μ := ⟨hμ⟩
  have hei : Measurable eventIndicator := measurable_const.indicator measurableSet_Ioo
  have heq (l : ℝ → ℝ) (hl : Measurable l) : observations l = (inferInstance : MeasurableSpace ℝ) := by
    let F := fun ω => (fieldAt (l ω) ω, fieldAt 0 ω)
    have hF : Measurable F := by dsimp [F,fieldAt]; fun_prop
    refine le_antisymm hF.comap_le ?_
    have ho : @Measurable ℝ ℝ (observations l) inferInstance (Prod.snd ∘ F) :=
      measurable_snd.comp (comap_measurable F)
    have eqf : Prod.snd ∘ F = id := by funext w; simp [F,fieldAt]
    rw [eqf] at ho
    simpa only [MeasurableSpace.comap_id] using ho.comap_le
  have hc (l : ℝ → ℝ) (hl : Measurable l) : μ[eventIndicator | observations l] = eventIndicator := by
    rw [heq l hl]
    apply condExp_of_stronglyMeasurable le_rfl hei.stronglyMeasurable
    exact (integrable_const (1:ℝ)).indicator measurableSet_Ioo
  have hX : Measurable (fieldAt 0) := by unfold fieldAt; fun_prop
  refine ⟨fun ω => by dsimp [fieldAt]; fun_prop, hX, fun y ω =>
    if y=ω then 1 - eventIndicator ω else eventIndicator ω, ?_, ?_, ?_⟩
  · apply Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd)
    · exact measurable_const.sub (hei.comp measurable_snd)
    · exact hei.comp measurable_snd
  · intro y
    rw [hc _ measurable_const]
    have hae : ∀ᵐ ω : ℝ ∂μ, ω ≠ y := ae_restrict_of_ae (volume.ae_ne y)
    filter_upwards [hae] with ω hω
    simp [Ne.symm hω]
  · rw [hc _ hX]
    intro h
    obtain ⟨ω,hω⟩ := h.exists
    change (if fieldAt 0 ω = ω then 1 - eventIndicator ω else eventIndicator ω) = eventIndicator ω at hω
    rw [show fieldAt 0 ω = ω by simp [fieldAt],if_pos rfl] at hω
    by_cases hw : ω ∈ Ioo (0:ℝ) (1/2)
    · rw [eventIndicator,Set.indicator_of_mem hw] at hω
      norm_num at hω
    · rw [eventIndicator,Set.indicator_of_notMem hw] at hω
      norm_num at hω
