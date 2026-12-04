import OMAStatements.S_arxiv_2503_19734

namespace OMA.P_arxiv_2503_19734

open OMA.S_arxiv_2503_19734 MeasureTheory Metric Set
open scoped ENNReal Pointwise

theorem solution : type_of% @OMA.S_arxiv_2503_19734.main := by
  intro k hk f hf
  let _ : NeZero k := ⟨hk.ne'⟩
  have hfin : Module.finrank ℝ (Space k) = k := finrank_euclideanSpace_fin
  constructor
  · intro A hA
    dsimp only [surface]
    rw [Measure.toSphere_apply' volume hA, hfin]
  · have hzero : (volume : Measure (Space k)) {0} = 0 := measure_singleton 0
    have hrest : (volume : Measure (Space k)).restrict ({0} : Set (Space k))ᶜ = volume :=
      Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simp [hzero])
    rw [← hrest, ← lintegral_subtype_comap (measurableSet_singleton (0 : Space k)).compl f]
    have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (μ := (volume : Measure (Space k)))
    rw [hfin] at hmp
    have hinv : ∀ x : ↥(({0} : Set (Space k))ᶜ),
        f x.val = (fun p : sphere (0 : Space k) 1 × Ioi (0 : ℝ) => f (p.2.val • p.1.val))
          (homeomorphUnitSphereProd (Space k) x) := fun x => by
      have hx : x.val ≠ 0 := x.2
      simp only [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe,
        smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
    have hstep := hmp.lintegral_comp_emb (homeomorphUnitSphereProd (Space k)).measurableEmbedding
      (fun p : sphere (0 : Space k) 1 × Ioi (0 : ℝ) => f (p.2.val • p.1.val))
    rw [lintegral_congr hinv, hstep]
    have hmeas_prod : Measurable (fun p : sphere (0 : Space k) 1 × Ioi (0 : ℝ) => f (p.2.val • p.1.val)) :=
      hf.comp ((continuous_subtype_val.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst)).measurable
    rw [lintegral_prod_symm _ hmeas_prod.aemeasurable]
    rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _
      (Measurable.ennreal_ofReal (continuous_subtype_val.measurable.pow_const (k - 1)))
      (Measurable.lintegral_prod_left' hmeas_prod)]
    have hsub := lintegral_subtype_comap (μ := (volume : Measure ℝ)) (s := Ioi (0 : ℝ))
      measurableSet_Ioi
      (fun r : ℝ => ENNReal.ofReal (r ^ (k - 1)) * ∫⁻ u, f (r • (u : Space k)) ∂surface k)
    exact hsub

end OMA.P_arxiv_2503_19734

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_19734.main :=
  OMA.P_arxiv_2503_19734.solution
