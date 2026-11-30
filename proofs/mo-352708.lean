import OMAStatements.S_mo_352708

open CompactlySupportedContinuousMap

theorem OMA.solution : type_of% @OMA.S_mo_352708.main := by
  intro X _ _ _ _ _ μ
  constructor
  · intro hreg
    let _ := hreg
    refine ⟨integralPositiveLinearMap μ, RealRMK.rieszMeasure_integralPositiveLinearMap, ?_⟩
    intro Λ he
    ext f
    change Λ f = ∫ x, f x ∂μ
    rw [← he, RealRMK.integral_rieszMeasure]
  · rintro ⟨Λ, rfl, _⟩
    infer_instance
