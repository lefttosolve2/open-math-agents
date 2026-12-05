import OMAStatements.S_mo_352708

open OMA.S_mo_352708

namespace OMA.P_mo_352708

end OMA.P_mo_352708

theorem OMA.solution : type_of% @OMA.S_mo_352708.main := by
  intro X _ _ _ _ _ μ
  constructor
  · intro h
    have := h
    refine ⟨CompactlySupportedContinuousMap.integralPositiveLinearMap μ,
      RealRMK.rieszMeasure_integralPositiveLinearMap, fun Λ hΛ => ?_⟩
    subst hΛ
    exact (RealRMK.integralPositiveLinearMap_rieszMeasure Λ).symm
  · rintro ⟨Λ, rfl, -⟩
    infer_instance
