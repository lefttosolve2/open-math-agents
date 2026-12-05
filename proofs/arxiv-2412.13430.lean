import OMAStatements.S_arxiv_2412_13430
import Mathlib

namespace OMA.P_arxiv_2412_13430

open MeasureTheory Set OMA.S_arxiv_2412_13430

lemma mix_moment {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) (hμ : HasSecondMoment μ)
    (hν : HasSecondMoment ν) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasSecondMoment (mix t μ ν) := by
  haveI := hμ.1
  haveI := hν.1
  refine ⟨⟨?_⟩, ?_⟩
  · simp only [mix, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ht0 (by linarith)]
    simp
  · simp only [mix]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ.2,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν.2⟩

end OMA.P_arxiv_2412_13430

open MeasureTheory Set OMA.S_arxiv_2412_13430 OMA.P_arxiv_2412_13430 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_13430.main := by
  intro d f D hbdd hf μ ν hμ hν
  set S := sSup (derivativeNorms D) with hS
  have hS0 : 0 ≤ S := le_trans (abs_nonneg (D μ 0)) (le_csSup hbdd ⟨μ, hμ, 0, rfl⟩)
  set σ := signedDiff μ ν hμ hν with hσ
  haveI : IsFiniteMeasure σ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖signedIntegral σ (D (mix t μ ν))‖ ≤ S * σ.variation.real univ := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hm := mix_moment μ ν hμ hν t ht.1.le ht.2
    have hb : ∀ᵐ x ∂σ.variation, ‖D (mix t μ ν) x‖ ≤ S := Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact le_csSup hbdd ⟨mix t μ ν, hm, x, rfl⟩
    have := VectorMeasure.norm_integral_le_of_norm_le_const (B := ContinuousLinearMap.mul ℝ ℝ) hb
    calc ‖signedIntegral σ (D (mix t μ ν))‖
        ≤ S * ‖ContinuousLinearMap.mul ℝ ℝ‖ * σ.variation.real univ := this
      _ ≤ S * 1 * σ.variation.real univ := by
          gcongr
          exact ContinuousLinearMap.opNorm_mul_le ℝ ℝ
      _ = S * σ.variation.real univ := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [hf μ ν hμ hν, ← Real.norm_eq_abs]
  calc ‖∫ t in (0 : ℝ)..1, signedIntegral σ (D (mix t μ ν))‖
      ≤ S * σ.variation.real univ * |1 - 0| := hint
    _ = S * σ.totalVariation.real univ := by
        rw [SignedMeasure.totalVariation_eq_variation]; norm_num
