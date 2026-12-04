import OMAStatements.S_arxiv_2412_13430

-- Problem: arxiv-2412.13430
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_13430.main := by
  intro d f D hbdd hrep μ ν hμ hν
  have hmix : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → OMA.S_arxiv_2412_13430.HasSecondMoment (OMA.S_arxiv_2412_13430.mix t μ ν) := by
    intro t ht0 ht1
    have hμ' := hμ
    have hν' := hν
    obtain ⟨hμp, hμm⟩ := hμ'
    obtain ⟨hνp, hνm⟩ := hν'
    unfold OMA.S_arxiv_2412_13430.HasSecondMoment OMA.S_arxiv_2412_13430.mix
    refine ⟨⟨?_⟩, ?_⟩
    · simp only [MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply,
        MeasureTheory.measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add ht0 (by linarith)]
      simp
    · rw [MeasureTheory.lintegral_add_measure, MeasureTheory.lintegral_smul_measure,
        MeasureTheory.lintegral_smul_measure]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμm,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hνm⟩
  have hS0 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x,
      |D (OMA.S_arxiv_2412_13430.mix t μ ν) x| ≤ sSup (OMA.S_arxiv_2412_13430.derivativeNorms D) := by
    intro t ht0 ht1 x
    exact le_csSup hbdd ⟨OMA.S_arxiv_2412_13430.mix t μ ν, hmix t ht0 ht1, x, rfl⟩
  have hSnn : 0 ≤ sSup (OMA.S_arxiv_2412_13430.derivativeNorms D) :=
    (abs_nonneg _).trans (hS0 0 le_rfl zero_le_one 0)
  have hfin : MeasureTheory.IsFiniteMeasure (OMA.S_arxiv_2412_13430.signedDiff μ ν hμ hν).variation := by
    rw [← MeasureTheory.SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖OMA.S_arxiv_2412_13430.signedIntegral (OMA.S_arxiv_2412_13430.signedDiff μ ν hμ hν) (D (OMA.S_arxiv_2412_13430.mix t μ ν))‖ ≤
        sSup (OMA.S_arxiv_2412_13430.derivativeNorms D) *
          (OMA.S_arxiv_2412_13430.signedDiff μ ν hμ hν).totalVariation.real Set.univ := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    unfold OMA.S_arxiv_2412_13430.signedIntegral
    have h1 := MeasureTheory.VectorMeasure.norm_integral_le_of_norm_le_const
      (μ := OMA.S_arxiv_2412_13430.signedDiff μ ν hμ hν) (f := D (OMA.S_arxiv_2412_13430.mix t μ ν))
      (B := ContinuousLinearMap.mul ℝ ℝ) (C := sSup (OMA.S_arxiv_2412_13430.derivativeNorms D))
      (Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs]
        exact hS0 t ht.1.le ht.2 x))
    rw [MeasureTheory.SignedMeasure.totalVariation_eq_variation]
    refine h1.trans ?_
    have h2 : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
    have h3 : 0 ≤ (OMA.S_arxiv_2412_13430.signedDiff μ ν hμ hν).variation.real Set.univ :=
      MeasureTheory.measureReal_nonneg
    have h4 : sSup (OMA.S_arxiv_2412_13430.derivativeNorms D) * ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤
        sSup (OMA.S_arxiv_2412_13430.derivativeNorms D) * 1 := mul_le_mul_of_nonneg_left h2 hSnn
    calc sSup (OMA.S_arxiv_2412_13430.derivativeNorms D) * ‖ContinuousLinearMap.mul ℝ ℝ‖ *
          (OMA.S_arxiv_2412_13430.signedDiff μ ν hμ hν).variation.real Set.univ
        ≤ sSup (OMA.S_arxiv_2412_13430.derivativeNorms D) * 1 *
          (OMA.S_arxiv_2412_13430.signedDiff μ ν hμ hν).variation.real Set.univ :=
          mul_le_mul_of_nonneg_right h4 h3
      _ = _ := by rw [mul_one]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs] at h
  rw [hrep μ ν hμ hν]
  simpa using h
