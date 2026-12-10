import OMAStatements.S_mo_407804
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_407804.main := by
  intro Ω H _ μ _ _ _ d j Φ f hf hae
  refine ⟨j (∫ ω, f ω ∂μ), ?_, ?_⟩
  · intro φ
    let L : H →L[ℂ] ℂ := (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ).comp j
    have h1 : (j (∫ ω, f ω ∂μ)) φ = L (∫ ω, f ω ∂μ) := rfl
    rw [h1, ← ContinuousLinearMap.integral_comp_comm L hf]
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    show (j (f ω)) φ = _
    rw [hω]
  · intro T hT
    ext φ
    rw [hT φ]
    have h1 : (j (∫ ω, f ω ∂μ)) φ = ((PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ).comp j) (∫ ω, f ω ∂μ) := rfl
    rw [h1, ← ContinuousLinearMap.integral_comp_comm _ hf]
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    show _ = (j (f ω)) φ
    rw [hω]
