import OMAStatements.S_mo_352708
import Mathlib

-- Problem: Any kind of result giving a sufficient condition for a measure to be a Riesz measure
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
-- A regular measure is the Riesz measure of its own integration functional, and a functional is
-- recovered from its Riesz measure by integration; conversely every Riesz measure is regular.

open MeasureTheory CompactlySupportedContinuousMap in
theorem OMA.solution : type_of% @OMA.S_mo_352708.main := by
  intro X _ _ _ _ _ μ
  constructor
  · intro hμ
    refine ⟨integralPositiveLinearMap μ, RealRMK.rieszMeasure_integralPositiveLinearMap, ?_⟩
    intro Λ hΛ
    subst hΛ
    exact (RealRMK.integralPositiveLinearMap_rieszMeasure Λ).symm
  · rintro ⟨Λ, hΛ, -⟩
    rw [← hΛ]
    infer_instance
