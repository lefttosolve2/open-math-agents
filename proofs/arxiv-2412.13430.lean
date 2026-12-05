import OMAStatements.S_arxiv_2412_13430

open MeasureTheory Set OMA.S_arxiv_2412_13430

lemma OMA.mix_snd {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (hμ : HasSecondMoment μ) (hν : HasSecondMoment ν) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasSecondMoment (mix t μ ν) := by
  obtain ⟨h1, h2⟩ := hμ
  obtain ⟨h3, h4⟩ := hν
  refine ⟨⟨?_⟩, ?_⟩
  · simp only [mix, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ht0 (by linarith)]
    simp
  · simp only [mix]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top h4⟩

lemma OMA.tv_fin {X : Type*} [MeasurableSpace X] (σ : SignedMeasure X) :
    IsFiniteMeasure σ.variation := by
  rw [← SignedMeasure.totalVariation_eq_variation]
  infer_instance

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_13430.main := by
  intro d f D hB hf μ ν hμ hν
  set M := sSup (derivativeNorms D)
  have hbound : ∀ ρ, HasSecondMoment ρ → ∀ x, |D ρ x| ≤ M := fun ρ hρ x =>
    le_csSup hB ⟨ρ, hρ, x, rfl⟩
  have key : ∀ t ∈ Set.uIoc (0:ℝ) 1, ‖signedIntegral (signedDiff μ ν hμ hν) (D (mix t μ ν))‖ ≤
      M * (signedDiff μ ν hμ hν).totalVariation.real univ := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have hm := OMA.mix_snd μ ν hμ hν t ht.1.le ht.2
    have := OMA.tv_fin (signedDiff μ ν hμ hν)
    have := VectorMeasure.norm_integral_le_of_norm_le_const (μ := signedDiff μ ν hμ hν)
      (f := D (mix t μ ν)) (B := ContinuousLinearMap.mul ℝ ℝ) (C := M)
      (Filter.Eventually.of_forall fun x => by simpa using hbound _ hm x)
    rw [ContinuousLinearMap.opNorm_mul, mul_one] at this
    rw [SignedMeasure.totalVariation_eq_variation]
    exact this
  rw [hf μ ν hμ hν]
  have := intervalIntegral.norm_integral_le_of_norm_le_const key
  rw [Real.norm_eq_abs] at this
  simpa only [sub_zero, abs_one, mul_one] using this
