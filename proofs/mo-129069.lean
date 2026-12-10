import OMAStatements.S_mo_129069
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_129069.main := by
  intro Ω m₀ μ _ m hm Y hY
  have hX : @Measurable Ω Ω m₀ m id := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_id]
    exact hm
  have hYm : AEMeasurable Y μ := hY.aemeasurable
  refine ⟨@condDistrib Ω Ω ℝ _ _ _ m₀ m Y id μ _, inferInstance, ?_, ?_⟩
  · have h := condExp_ae_eq_integral_condDistrib (mβ := m) hX hYm (f := fun y : ℝ => y)
      stronglyMeasurable_id hY
    rw [MeasurableSpace.comap_id] at h
    exact h
  · intro A B hA hB
    have hA' : MeasurableSet[m.comap id] A := by
      rw [MeasurableSpace.comap_id]
      exact hA
    exact setLIntegral_condDistrib_of_measurableSet (mβ := m) hX hYm hB hA'
