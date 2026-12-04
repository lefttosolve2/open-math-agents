import OMAStatements.S_arxiv_2412_13430

open MeasureTheory Set OMA.S_arxiv_2412_13430

namespace OMA

lemma mix_hasSecondMoment {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : HasSecondMoment μ) (hν : HasSecondMoment ν) {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : HasSecondMoment (mix t μ ν) := by
  let := hμ.1
  let := hν.1
  refine ⟨⟨?_⟩, ?_⟩
  · simp only [mix, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
      mul_one, ← ENNReal.ofReal_add ht₀ (sub_nonneg.mpr ht₁),
      show t + (1 - t) = 1 by ring, ENNReal.ofReal_one]
  · simp only [mix, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ.2,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν.2⟩

lemma signedIntegral_norm_le {X : Type*} [MeasurableSpace X]
    (σ : SignedMeasure X) (g : X → ℝ) {C : ℝ} (h : ∀ x, ‖g x‖ ≤ C) :
    ‖signedIntegral σ g‖ ≤ C * σ.totalVariation.real univ := by
  let : IsFiniteMeasure σ.variation := by
    rw [← σ.totalVariation_eq_variation]
    infer_instance
  simpa only [signedIntegral, ContinuousLinearMap.opNorm_mul, mul_one,
    ← SignedMeasure.totalVariation_eq_variation] using
    (VectorMeasure.norm_integral_le_of_norm_le_const (μ := σ)
      (B := ContinuousLinearMap.mul ℝ ℝ) (f := g) (Filter.Eventually.of_forall h))

end OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_13430.main := by
  intro d f D hD hformula μ ν hμ hν
  rw [hformula μ ν hμ hν, ← Real.norm_eq_abs]
  have hbound : ∀ t ∈ uIoc (0 : ℝ) 1,
      ‖signedIntegral (signedDiff μ ν hμ hν) (D (mix t μ ν))‖ ≤
        sSup (derivativeNorms D) * (signedDiff μ ν hμ hν).totalVariation.real univ := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    apply OMA.signedIntegral_norm_le
    intro x
    rw [Real.norm_eq_abs]
    exact le_csSup hD ⟨mix t μ ν, OMA.mix_hasSecondMoment hμ hν ht.1.le ht.2, x, rfl⟩
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound
