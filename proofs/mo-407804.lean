import OMAStatements.S_mo_407804

namespace OMA.P_mo_407804

open OMA.S_mo_407804 MeasureTheory SchwartzMap

theorem solution : type_of% @OMA.S_mo_407804.main := by
  intro Ω H _ μ _ _ _ d j Φ f hf hΦ
  let T : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ := j (∫ ω, f ω ∂μ)
  have hT : ∀ φ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ, T φ = ∫ ω, Φ ω φ ∂μ := by
    intro φ
    let L : H →L[ℂ] ℂ := (PointwiseConvergenceCLM.evalCLM _ ℂ φ).comp j
    have h1 : L (∫ ω, f ω ∂μ) = ∫ ω, L (f ω) ∂μ := (L.integral_comp_comm hf).symm
    have h2 : (∫ ω, L (f ω) ∂μ) = ∫ ω, Φ ω φ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hΦ] with ω hω
      change j (f ω) φ = Φ ω φ
      rw [hω]
    exact h1.trans h2
  refine ⟨T, hT, ?_⟩
  intro T' hT'
  ext φ
  rw [hT' φ, ← hT φ]

end OMA.P_mo_407804

theorem OMA.solution : type_of% @OMA.S_mo_407804.main :=
  OMA.P_mo_407804.solution
