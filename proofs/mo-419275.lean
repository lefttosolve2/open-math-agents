import OMAStatements.S_mo_419275

open OMA.S_mo_419275

namespace OMA.P_mo_419275
end OMA.P_mo_419275

open MeasureTheory ProbabilityTheory in
open scoped NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_419275.main := by
  intro Ω _ P _ F W hW _ _
  refine ⟨fun _ => stronglyMeasurable_const, fun _ _ => rfl, ?_⟩
  intro h
  have h1 := h 1
  have hbot : (Filtration.natural (m := inferInstance) (zeroProcess Ω)
      (fun _ => stronglyMeasurable_const) : Filtration ℝ≥0 _) 1 = ⊥ := by
    change (⨆ j, ⨆ (_ : j ≤ (1 : ℝ≥0)), MeasurableSpace.comap (zeroProcess Ω j) _) = ⊥
    simp only [iSup_eq_bot]
    intro i _
    exact MeasurableSpace.comap_const (0 : ℝ)
  rw [hbot] at h1
  obtain ⟨c, hc⟩ := stronglyMeasurable_bot_iff.mp h1
  have hlaw := (hW.toIsPreBrownianReal.hasLaw_eval 1).map_eq
  rw [hc] at hlaw
  have h2 : (Measure.map (fun _ : Ω => c) P) {c} = 1 := by
    rw [Measure.map_const]
    simp
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [hlaw, measure_singleton] at h2
  exact zero_ne_one h2
