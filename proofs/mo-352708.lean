import OMAStatements.S_mo_352708

open CompactlySupported MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_352708.main := by
  intro X _ _ _ _ _ μ
  constructor
  · intro hreg
    have : μ.Regular := hreg
    refine ⟨CompactlySupportedContinuousMap.integralPositiveLinearMap μ,
      RealRMK.rieszMeasure_integralPositiveLinearMap, ?_⟩
    intro Λ hΛ
    ext f
    simp [← hΛ]
  · rintro ⟨Λ, hΛ, _⟩
    rw [← hΛ]
    infer_instance
