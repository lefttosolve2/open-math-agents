import OMAStatements.S_mo_407804

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_407804.main := by
  intro Ω H _ μ _ _ _ d j Φ f hf hae
  have hpair (φ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
      j (∫ ω, f ω ∂μ) φ = ∫ ω, Φ ω φ ∂μ := by
    let L := (PointwiseConvergenceCLM.evalCLM _ _ φ).comp j
    change L (∫ ω, f ω ∂μ) = _
    rw [← L.integral_comp_comm hf]
    apply integral_congr_ae
    filter_upwards [hae] with ω hω
    change j (f ω) φ = Φ ω φ
    rw [hω]
  refine ⟨j (∫ ω, f ω ∂μ), hpair, ?_⟩
  intro T hT
  ext φ
  exact (hT φ).trans (hpair φ).symm
