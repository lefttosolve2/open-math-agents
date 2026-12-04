import OMAStatements.S_mo_453833

open OMA.S_mo_453833 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_453833.main := by
  intro μ X
  have hind : Measurable eventIndicator :=
    (measurable_const.indicator measurableSet_Ioo)
  have hle : ∀ loc : ℝ → ℝ, Measurable loc → observations loc ≤ (inferInstance : MeasurableSpace ℝ) := by
    intro loc hloc
    apply measurable_iff_comap_le.mp
    have : Measurable fun ω : ℝ => (fieldAt (loc ω) ω, fieldAt 0 ω) := by
      unfold fieldAt
      fun_prop
    exact this
  have hsm : ∀ loc : ℝ → ℝ, Measurable[observations loc] eventIndicator := by
    intro loc
    have h1 : Measurable[observations loc] (fun ω : ℝ => (fieldAt (loc ω) ω, fieldAt 0 ω)) :=
      comap_measurable _
    have h2 : Measurable[observations loc] (fun ω : ℝ => ω) := by
      have e : (fun ω : ℝ => ω) = Prod.snd ∘ (fun ω : ℝ => (fieldAt (loc ω) ω, fieldAt 0 ω)) := by
        funext ω; simp [fieldAt]
      rw [e]
      exact measurable_snd.comp h1
    exact hind.comp h2
  have hce : ∀ loc : ℝ → ℝ, Measurable loc →
      μ[eventIndicator | observations loc] =ᵐ[μ] eventIndicator := by
    intro loc hloc
    haveI : IsFiniteMeasure μ := by
      show IsFiniteMeasure (volume.restrict (Icc (0:ℝ) 1))
      infer_instance
    have hint : Integrable eventIndicator μ := by
      unfold eventIndicator
      exact (integrable_const (1:ℝ)).indicator measurableSet_Ioo
    exact (condExp_of_stronglyMeasurable (hle loc hloc) (hsm loc).stronglyMeasurable hint).eventuallyEq
  have h01 : ∀ ω, eventIndicator ω = 0 ∨ eventIndicator ω = 1 := by
    intro ω
    unfold eventIndicator
    rw [Set.indicator_apply]
    split_ifs <;> simp
  refine ⟨?_, ?_, fun y ω => if ω = y then 1 - eventIndicator ω else eventIndicator ω, ?_, ?_, ?_⟩
  · intro ω
    unfold fieldAt
    fun_prop
  · show Measurable (fieldAt 0)
    unfold fieldAt
    fun_prop
  · have hm : MeasurableSet {q : ℝ × ℝ | q.2 = q.1} :=
      measurableSet_eq_fun measurable_snd measurable_fst
    show Measurable fun q : ℝ × ℝ => if q.2 = q.1 then 1 - eventIndicator q.2 else eventIndicator q.2
    exact Measurable.ite hm ((measurable_const.sub (hind.comp measurable_snd))) (hind.comp measurable_snd)
  · intro y
    have h1 : ∀ᵐ ω ∂(volume : Measure ℝ), ω ≠ y := by
      rw [ae_iff]; simpa using measure_singleton y
    have h2 : ∀ᵐ ω ∂μ, ω ≠ y := ae_restrict_of_ae h1
    have h3 := hce (fun _ => y) measurable_const
    filter_upwards [h2, h3] with ω hω hω3
    simp [hω, hω3]
  · intro h
    have h3 := hce X (by show Measurable (fieldAt 0); unfold fieldAt; fun_prop)
    have h4 : ∀ᵐ ω ∂μ, False := by
      filter_upwards [h, h3] with ω hω hω3
      have hX : X ω = ω := by simp [X, fieldAt]
      simp only [hX, if_true] at hω
      rw [hω3] at hω
      rcases h01 ω with h0 | h0 <;> rw [h0] at hω <;> norm_num at hω
    have : Filter.NeBot (ae μ) := ae_neBot.2 (by simp [μ])
    exact h4.exists.elim fun _ h => h

