import OMAStatements.S_arxiv_2503_19734

open MeasureTheory Metric Set OMA.S_arxiv_2503_19734

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_19734.main := by
  intro k hk f hf
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hdim : Module.finrank ℝ (Space k) = k := by simp [Space]
  refine ⟨fun A hA => ?_, ?_⟩
  · unfold surface
    rw [(volume : Measure (Space k)).toSphere_apply' hA, hdim]
  · have hmeas_g : Measurable (fun p : sphere (0 : Space k) 1 × Ioi (0 : ℝ) =>
        f (p.2.val • (p.1 : Space k))) :=
      hf.comp ((continuous_subtype_val.comp continuous_snd).smul
        (continuous_subtype_val.comp continuous_fst)).measurable
    have hcomp : ∀ x : ({(0 : Space k)}ᶜ : Set (Space k)),
        f ((homeomorphUnitSphereProd (Space k) x).2.val •
          ((homeomorphUnitSphereProd (Space k) x).1 : Space k)) = f x.val := fun x => by
      have h := congrArg Subtype.val ((homeomorphUnitSphereProd (Space k)).symm_apply_apply x)
      exact congrArg f h
    have hmp := (volume : Measure (Space k)).measurePreserving_homeomorphUnitSphereProd
    have h1 : (∫⁻ x : Space k, f x) =
        ∫⁻ x : ({(0 : Space k)}ᶜ : Set (Space k)), f x.val ∂(volume.comap Subtype.val) := by
      have hs := setLIntegral_subtype (measurableSet_singleton (0 : Space k)).compl
        (μ := (volume : Measure (Space k))) Set.univ f
      simp only [Subtype.coe_image_univ, Measure.restrict_univ] at hs
      have h0 : (∫⁻ x : Space k, f x) = ∫⁻ x in ({(0 : Space k)}ᶜ : Set (Space k)), f x := by
        rw [← setLIntegral_univ, ← Set.union_compl_self ({(0 : Space k)} : Set (Space k)),
          lintegral_union (measurableSet_singleton (0 : Space k)).compl disjoint_compl_right,
          setLIntegral_measure_zero _ _ (measure_singleton (0 : Space k)), zero_add]
      exact h0.trans hs.symm
    have h2 : (∫⁻ x : ({(0 : Space k)}ᶜ : Set (Space k)), f x.val ∂(volume.comap Subtype.val)) =
        ∫⁻ p : sphere (0 : Space k) 1 × Ioi (0 : ℝ), f (p.2.val • (p.1 : Space k))
          ∂((surface k).prod (Measure.volumeIoiPow (k - 1))) := by
      have hl := hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
        (fun p : sphere (0 : Space k) 1 × Ioi (0 : ℝ) => f (p.2.val • (p.1 : Space k)))
      simp only [Function.comp_def, hcomp] at hl
      have hvol : Measure.volumeIoiPow (Module.finrank ℝ (Space k) - 1) =
          Measure.volumeIoiPow (k - 1) := by rw [hdim]
      rw [hvol] at hl
      exact hl
    haveI : SFinite (surface k) := by unfold surface; infer_instance
    rw [h1, h2, lintegral_prod_symm _ hmeas_g.aemeasurable]
    unfold Measure.volumeIoiPow
    have hmeas_dens : Measurable (fun x : Ioi (0 : ℝ) => ENNReal.ofReal (x.val ^ (k - 1))) :=
      ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const _)
    have hmeas_inner : Measurable
        (fun y : Ioi (0 : ℝ) => ∫⁻ x : sphere (0 : Space k) 1, f (y.val • (x : Space k)) ∂surface k) :=
      hmeas_g.lintegral_prod_left'
    rw [lintegral_withDensity_eq_lintegral_mul _ hmeas_dens hmeas_inner]
    have hi := setLIntegral_subtype (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (μ := (volume : Measure ℝ)) Set.univ
      (fun r : ℝ => ENNReal.ofReal (r ^ (k - 1)) * ∫⁻ u, f (r • (u : Space k)) ∂surface k)
    simp only [Subtype.coe_image_univ, Measure.restrict_univ] at hi
    exact hi
