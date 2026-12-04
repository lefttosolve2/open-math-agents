import OMAStatements.S_arxiv_2412_13430
import Mathlib

open MeasureTheory Set

namespace OMA.X_arxiv_2412_13430
open OMA.S_arxiv_2412_13430

lemma mix_moment {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (hμ : HasSecondMoment μ) (hν : HasSecondMoment ν) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    HasSecondMoment (mix t μ ν) := by
  obtain ⟨h1, h2⟩ := hμ
  obtain ⟨h3, h4⟩ := hν
  refine ⟨⟨?_⟩, ?_⟩
  · simp only [mix, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ht.1.le (by linarith [ht.2])]
    simp
  · simp only [mix]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top h4⟩

end OMA.X_arxiv_2412_13430

open OMA.S_arxiv_2412_13430 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_13430.main := by
  intro d f D hB hf μ ν hμ hν
  rw [hf μ ν hμ hν]
  set M := sSup (derivativeNorms D)
  set σ := signedDiff μ ν hμ hν
  have hM0 : 0 ≤ M := by
    refine le_trans (abs_nonneg (D μ 0)) (le_csSup hB ⟨μ, hμ, 0, rfl⟩)
  have hσ : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, (∀ x, |g x| ≤ M) →
      |signedIntegral σ g| ≤ M * σ.totalVariation.real univ := by
    intro g hg
    rw [SignedMeasure.totalVariation_eq_variation]
    have : IsFiniteMeasure σ.variation := by
      rw [← SignedMeasure.totalVariation_eq_variation]
      unfold SignedMeasure.totalVariation
      infer_instance
    have := VectorMeasure.norm_integral_le_of_norm_le_const (μ := σ)
      (B := ContinuousLinearMap.mul ℝ ℝ) (f := g) (C := M) (ae_of_all _ hg)
    have hn : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
    have h0 : 0 ≤ σ.variation.real univ := measureReal_nonneg
    calc |signedIntegral σ g| = ‖σ.integral g (ContinuousLinearMap.mul ℝ ℝ)‖ := rfl
      _ ≤ M * ‖ContinuousLinearMap.mul ℝ ℝ‖ * σ.variation.real univ := this
      _ ≤ M * 1 * σ.variation.real univ := by gcongr
      _ = _ := by ring
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (C := M * σ.totalVariation.real univ)
    (f := fun t => signedIntegral σ (D (mix t μ ν))) ?_
  · simpa using this
  intro t ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  refine hσ _ fun x => le_csSup hB ⟨mix t μ ν, OMA.X_arxiv_2412_13430.mix_moment μ ν hμ hν ht, x, rfl⟩

