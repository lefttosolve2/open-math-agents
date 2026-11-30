import OMAStatements.S_arxiv_2503_19734

open MeasureTheory Metric Set
open scoped ENNReal Pointwise

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_19734.main := by
  intro k hk f hf
  have hdim : Module.finrank ℝ (OMA.S_arxiv_2503_19734.Space k) = k :=
    finrank_euclideanSpace_fin
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nontrivial (OMA.S_arxiv_2503_19734.Space k) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, hk⟩ (1 : ℝ), ?_⟩⟩
    intro h0
    have h1 := congrArg (fun v : OMA.S_arxiv_2503_19734.Space k => v ⟨0, hk⟩) h0
    simp at h1
  unfold OMA.S_arxiv_2503_19734.surface
  constructor
  · intro A hA
    simpa [hdim] using
      (volume : Measure (OMA.S_arxiv_2503_19734.Space k)).toSphere_apply' hA
  · have hmp := (volume : Measure (OMA.S_arxiv_2503_19734.Space k)).measurePreserving_homeomorphUnitSphereProd
    rw [hdim] at hmp
    have h1 : (∫⁻ x, f x) =
        ∫⁻ x : ({(0 : OMA.S_arxiv_2503_19734.Space k)}ᶜ : Set _), f x.1
          ∂((volume : Measure (OMA.S_arxiv_2503_19734.Space k)).comap (↑)) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
    have h2 : (∫⁻ x : ({(0 : OMA.S_arxiv_2503_19734.Space k)}ᶜ : Set _), f x.1
          ∂((volume : Measure (OMA.S_arxiv_2503_19734.Space k)).comap (↑))) =
        ∫⁻ p : sphere (0 : OMA.S_arxiv_2503_19734.Space k) 1 × Ioi (0 : ℝ),
          f (p.2.1 • (p.1 : OMA.S_arxiv_2503_19734.Space k))
          ∂((volume : Measure (OMA.S_arxiv_2503_19734.Space k)).toSphere.prod (Measure.volumeIoiPow (k - 1))) := by
      have hcomp := hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
        (fun p : sphere (0 : OMA.S_arxiv_2503_19734.Space k) 1 × Ioi (0 : ℝ) =>
          f (p.2.1 • (p.1 : OMA.S_arxiv_2503_19734.Space k)))
      rw [← hcomp]
      refine lintegral_congr fun x => ?_
      have hsymm : (homeomorphUnitSphereProd (OMA.S_arxiv_2503_19734.Space k) x).2.1 •
          ((homeomorphUnitSphereProd (OMA.S_arxiv_2503_19734.Space k) x).1 :
            OMA.S_arxiv_2503_19734.Space k) = x.1 := by
        have hx : (x : OMA.S_arxiv_2503_19734.Space k) ≠ 0 := x.2
        simp [homeomorphUnitSphereProd, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]
      rw [hsymm]
    have hmeas_prod : Measurable (fun p : sphere (0 : OMA.S_arxiv_2503_19734.Space k) 1 × Ioi (0 : ℝ) =>
        f (p.2.1 • (p.1 : OMA.S_arxiv_2503_19734.Space k))) :=
      hf.comp ((continuous_subtype_val.comp continuous_snd).smul
        (continuous_subtype_val.comp continuous_fst)).measurable
    have h3 : (∫⁻ p : sphere (0 : OMA.S_arxiv_2503_19734.Space k) 1 × Ioi (0 : ℝ),
          f (p.2.1 • (p.1 : OMA.S_arxiv_2503_19734.Space k))
          ∂((volume : Measure (OMA.S_arxiv_2503_19734.Space k)).toSphere.prod (Measure.volumeIoiPow (k - 1)))) =
        ∫⁻ r : Ioi (0 : ℝ), (∫⁻ u, f (r.1 • (u : OMA.S_arxiv_2503_19734.Space k))
          ∂(volume : Measure (OMA.S_arxiv_2503_19734.Space k)).toSphere) ∂(Measure.volumeIoiPow (k - 1)) :=
      lintegral_prod_symm _ hmeas_prod.aemeasurable
    have h4 : (∫⁻ r : Ioi (0 : ℝ), (∫⁻ u, f (r.1 • (u : OMA.S_arxiv_2503_19734.Space k))
          ∂(volume : Measure (OMA.S_arxiv_2503_19734.Space k)).toSphere) ∂(Measure.volumeIoiPow (k - 1))) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (k - 1)) *
          (∫⁻ u, f (r • (u : OMA.S_arxiv_2503_19734.Space k))
            ∂(volume : Measure (OMA.S_arxiv_2503_19734.Space k)).toSphere) := by
      rw [Measure.volumeIoiPow]
      rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)]
      · exact lintegral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => ENNReal.ofReal (r ^ (k - 1)) *
            ∫⁻ u, f (r • (u : OMA.S_arxiv_2503_19734.Space k))
              ∂(volume : Measure (OMA.S_arxiv_2503_19734.Space k)).toSphere)
      · exact hmeas_prod.lintegral_prod_left'
    rw [h1, h2, h3, h4]
