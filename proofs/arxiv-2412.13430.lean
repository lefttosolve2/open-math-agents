import OMAStatements.S_arxiv_2412_13430
import Mathlib

namespace OMA.S_arxiv_2412_13430

open MeasureTheory Set

lemma fin_var {X : Type*} [MeasurableSpace X] (σ : SignedMeasure X) : IsFiniteMeasure σ.variation := by
  rw [← SignedMeasure.totalVariation_eq_variation]
  unfold SignedMeasure.totalVariation
  infer_instance

lemma mix_moment {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (hμ : HasSecondMoment μ) (hν : HasSecondMoment ν) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasSecondMoment (mix t μ ν) := by
  obtain ⟨hμp, hμm⟩ := hμ
  obtain ⟨hνp, hνm⟩ := hν
  refine ⟨⟨?_⟩, ?_⟩
  · simp only [mix, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ht0 (by linarith)]
    simp
  · simp only [mix]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμm,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hνm⟩

end OMA.S_arxiv_2412_13430

open MeasureTheory Set OMA.S_arxiv_2412_13430 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_13430.main := by
  intro d f D hbdd hrep μ ν hμ hν
  set σ := signedDiff μ ν hμ hν with hσ
  set S := sSup (derivativeNorms D) with hS
  have hmemS : ∀ m, HasSecondMoment m → ∀ x, |D m x| ≤ S :=
    fun m hm x => le_csSup hbdd ⟨m, hm, x, rfl⟩
  have hS0 : 0 ≤ S := le_trans (abs_nonneg _) (hmemS μ hμ 0)
  haveI := fin_var σ
  have hB : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  have hTV : 0 ≤ σ.variation.real univ := measureReal_nonneg
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖signedIntegral σ (D (mix t μ ν))‖ ≤ S * σ.variation.real univ := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hm := mix_moment μ ν hμ hν t ht.1.le ht.2
    have h1 := VectorMeasure.norm_integral_le_of_norm_le_const (μ := σ)
      (B := ContinuousLinearMap.mul ℝ ℝ) (f := D (mix t μ ν)) (C := S)
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hmemS _ hm x)
    calc ‖signedIntegral σ (D (mix t μ ν))‖ ≤ S * ‖ContinuousLinearMap.mul ℝ ℝ‖ * σ.variation.real univ := h1
      _ ≤ S * 1 * σ.variation.real univ := by gcongr
      _ = S * σ.variation.real univ := by ring
  rw [hrep μ ν hμ hν, SignedMeasure.totalVariation_eq_variation, ← Real.norm_eq_abs]
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa using this
