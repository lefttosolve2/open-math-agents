import OMAStatements.S_mo_419275

open MeasureTheory ProbabilityTheory OMA.S_mo_419275
open scoped NNReal ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_419275.main := by
  intro Ω _ P _ F W hW _ _
  refine ⟨stronglyAdapted_const F (0 : ℝ), fun _ _ => rfl, ?_⟩
  intro h
  have hm := (h (1 : ℝ≥0)).measurable
  have hb : Filtration.natural (m := inferInstance) (zeroProcess Ω) (fun _ => stronglyMeasurable_const) 1 = ⊥ := by
    change (⨆ j ≤ (1 : ℝ≥0), MeasurableSpace.comap (fun _ : Ω => (0 : ℝ)) inferInstance) = ⊥
    simp
  rw [hb] at hm
  obtain ⟨c, hc⟩ := eq_const_of_measurable_bot hm
  have hcov := hW.toIsPreBrownianReal.covariance_eval 1 1
  rw [hc, covariance_const_left] at hcov
  norm_num at hcov
