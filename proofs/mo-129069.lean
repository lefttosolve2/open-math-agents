import OMAStatements.S_mo_129069

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_129069.main := by
  intro Ω m₀ μ _ m hm Y hY
  have hX : @Measurable Ω Ω m₀ m id := measurable_id'' hm
  refine ⟨@condDistrib Ω Ω ℝ _ _ _ m₀ m Y id μ _, inferInstance, ?_, fun A B hA hB => ?_⟩
  · have := @condExp_ae_eq_integral_condDistrib' Ω Ω m₀ μ _ id m ℝ _ _ _ _ _ _ Y hX hY
    rw [MeasurableSpace.comap_id] at this
    exact this
  · have hA' : MeasurableSet[m.comap id] A := by rw [MeasurableSpace.comap_id]; exact hA
    exact setLIntegral_condDistrib_of_measurableSet (mβ := m) hX hY.1.aemeasurable hB hA'
