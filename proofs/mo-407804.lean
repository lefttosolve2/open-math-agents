import OMAStatements.S_mo_407804

open MeasureTheory SchwartzMap

theorem OMA.solution : type_of% @OMA.S_mo_407804.main := by
  intro Ω H _ μ _ _ _ d j Φ f hf hΦ
  have hpair (φ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
      (j (∫ ω, f ω ∂μ)) φ = ∫ ω, Φ ω φ ∂μ := by
    let pair : H →L[ℂ] ℂ := (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ).comp j
    change pair (∫ ω, f ω ∂μ) = ∫ ω, Φ ω φ ∂μ
    calc
      _ = ∫ ω, pair (f ω) ∂μ := ((pair.restrictScalars ℝ).integral_comp_comm hf).symm
      _ = _ := integral_congr_ae (hΦ.mono fun ω h => congrArg (fun T => T φ) h)
  refine ⟨j (∫ ω, f ω ∂μ), hpair, ?_⟩
  intro T hT
  ext φ
  exact (hT φ).trans (hpair φ).symm
