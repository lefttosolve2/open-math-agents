import OMAStatements.S_mo_419275

namespace OMA.P_mo_419275

open OMA.S_mo_419275 MeasureTheory ProbabilityTheory
open scoped NNReal

theorem solution : type_of% @OMA.S_mo_419275.main := by
  intro Ω mΩ P _ F W hW _ _
  refine ⟨fun _ => stronglyMeasurable_const, fun _ _ => rfl, ?_⟩
  intro hadapt
  have hbot : Filtration.natural (m := mΩ) (zeroProcess Ω) (fun _ => stronglyMeasurable_const) 1 = ⊥ := by
    apply le_antisymm _ bot_le
    refine iSup₂_le fun s _ => ?_
    intro U hU
    obtain ⟨V, _, rfl⟩ := hU
    rw [MeasurableSpace.measurableSet_bot_iff]
    by_cases h0 : (0 : ℝ) ∈ V
    · right
      ext ω
      simp [zeroProcess, h0]
    · left
      ext ω
      simp [zeroProcess, h0]
  have hmeas_bot : Measurable[⊥] (W 1) := by
    have h1 := (hadapt 1).measurable
    rwa [hbot] at h1
  have hne : Nonempty Ω := by
    by_contra h
    have hempty : (Set.univ : Set Ω) = ∅ := by
      ext ω
      exact absurd ⟨ω⟩ h
    have h1 : P Set.univ = 1 := measure_univ
    rw [hempty, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hne
  let c : ℝ := W 1 ω₀
  have hconst : ∀ ω : Ω, W 1 ω = c := by
    have hset : MeasurableSet[⊥] ((W 1) ⁻¹' {c}) := hmeas_bot (measurableSet_singleton c)
    rw [MeasurableSpace.measurableSet_bot_iff] at hset
    rcases hset with hemp | huniv
    · exfalso
      have hmem : ω₀ ∈ (W 1) ⁻¹' {c} := rfl
      rw [hemp] at hmem
      exact hmem
    · intro ω
      have hmem : ω ∈ (W 1) ⁻¹' {c} := by rw [huniv]; trivial
      exact hmem
  have hlaw : P.map (W 1) = gaussianReal 0 1 := (hW.toIsPreBrownianReal.hasLaw_eval 1).map_eq
  have hmeas_W : AEMeasurable (W 1) P := (hW.toIsPreBrownianReal.hasLaw_eval 1).aemeasurable
  have hlhs : (P.map (W 1)) {c} = 1 := by
    rw [Measure.map_apply_of_aemeasurable hmeas_W (measurableSet_singleton c)]
    have hpre : (W 1) ⁻¹' {c} = Set.univ := by
      ext ω
      simp [hconst ω]
    rw [hpre, measure_univ]
  have hrhs : gaussianReal 0 (1 : ℝ≥0) {c} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton
  rw [hlaw, hrhs] at hlhs
  exact zero_ne_one hlhs

end OMA.P_mo_419275

theorem OMA.solution : type_of% @OMA.S_mo_419275.main :=
  OMA.P_mo_419275.solution
