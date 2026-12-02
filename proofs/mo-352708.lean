import OMAStatements.S_mo_352708
import Mathlib

open CompactlySupported MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_352708.main := by
  intro X _ _ _ _ _ μ
  constructor
  · intro hμ
    haveI := hμ
    refine ⟨CompactlySupportedContinuousMap.integralPositiveLinearMap μ,
      RealRMK.rieszMeasure_integralPositiveLinearMap, ?_⟩
    intro Λ hΛ
    subst hΛ
    exact (RealRMK.integralPositiveLinearMap_rieszMeasure (Λ := Λ)).symm
  · rintro ⟨Λ, hΛ, -⟩
    rw [← hΛ]
    infer_instance
