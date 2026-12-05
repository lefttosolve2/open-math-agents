import OMAStatements.S_arxiv_2412_13430
import Mathlib

open MeasureTheory Set OMA.S_arxiv_2412_13430

theorem OMA.aux_mix_2412 {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (hμ : HasSecondMoment μ) (hν : HasSecondMoment ν) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasSecondMoment (mix t μ ν) := by
  haveI := hμ.1
  haveI := hν.1
  refine ⟨⟨?_⟩, ?_⟩
  · show (ENNReal.ofReal t • μ + ENNReal.ofReal (1 - t) • ν) univ = 1
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ht0 (by linarith)]
    norm_num
  · show (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(ENNReal.ofReal t • μ + ENNReal.ofReal (1 - t) • ν)) < ⊤
    simp only [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ.2,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν.2⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_13430.main := by
  intro d f D hbdd hform μ ν hμ hν
  rw [hform μ ν hμ hν]
  have hM : ∀ ρ, HasSecondMoment ρ → ∀ x, |D ρ x| ≤ sSup (derivativeNorms D) :=
    fun ρ hρ x => le_csSup hbdd ⟨ρ, hρ, x, rfl⟩
  have hfin : IsFiniteMeasure (signedDiff μ ν hμ hν).variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖signedIntegral (signedDiff μ ν hμ hν) (D (mix t μ ν))‖ ≤
        sSup (derivativeNorms D) * (signedDiff μ ν hμ hν).totalVariation.real univ := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hmix := OMA.aux_mix_2412 μ ν hμ hν t ht.1.le ht.2
    have h1 := VectorMeasure.norm_integral_le_of_norm_le_const (μ := signedDiff μ ν hμ hν)
      (B := ContinuousLinearMap.mul ℝ ℝ) (f := D (mix t μ ν)) (C := sSup (derivativeNorms D))
      (Filter.Eventually.of_forall fun x => hM _ hmix x)
    have hB : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
    have hM0 : 0 ≤ sSup (derivativeNorms D) := (abs_nonneg _).trans (hM _ hmix 0)
    rw [SignedMeasure.totalVariation_eq_variation]
    calc ‖signedIntegral (signedDiff μ ν hμ hν) (D (mix t μ ν))‖
        ≤ sSup (derivativeNorms D) * ‖ContinuousLinearMap.mul ℝ ℝ‖ *
          (signedDiff μ ν hμ hν).variation.real univ := h1
      _ ≤ sSup (derivativeNorms D) * 1 * (signedDiff μ ν hμ hν).variation.real univ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hM0) measureReal_nonneg
      _ = sSup (derivativeNorms D) * (signedDiff μ ν hμ hν).variation.real univ := by
        rw [mul_one]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [sub_zero, abs_one, mul_one] at h2
  exact h2
