import OMAStatements.S_mo_407804
import Mathlib

open MeasureTheory SchwartzMap

theorem OMA.solution : type_of% @OMA.S_mo_407804.main := by
  intro Ω H _ μ _ _ _ d j Φ f hf hae
  have key : ∀ φ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
      (j (∫ ω, f ω ∂μ)) φ = ∫ ω, Φ ω φ ∂μ := by
    intro φ
    let L : H →L[ℂ] ℂ := (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ).comp j
    have h1 : ∫ ω, L (f ω) ∂μ = L (∫ ω, f ω ∂μ) :=
      ContinuousLinearMap.integral_comp_comm L hf
    have h2 : ∫ ω, Φ ω φ ∂μ = ∫ ω, L (f ω) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hae] with ω hω
      show Φ ω φ = (j (f ω)) φ
      rw [hω]
    rw [h2, h1]
    rfl
  refine ⟨j (∫ ω, f ω ∂μ), key, ?_⟩
  intro T hT
  refine DFunLike.ext _ _ fun φ => ?_
  rw [hT φ, key φ]
