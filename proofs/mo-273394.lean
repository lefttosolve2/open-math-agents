import OMAStatements.S_mo_273394
import Mathlib

/-!
# Proof for mo-273394: Positivity of Gaussian odd-sign moment

Given `φ : ℝ → ℝ` with `φ (-x) < φ x` for all `x > 0`, `β > 0`, and `x ↦ x * φ (β * x)` integrable
with respect to `μ = gaussianReal 0 1`:
1. `μ` is invariant under negation `x ↦ -x`, so `∫ x, (-x) * φ (β * (-x)) ∂μ = ∫ x, x * φ (β * x) ∂μ`.
2. Summing the two gives `2 * ∫ x, x * φ (β * x) ∂μ = ∫ x, (x * φ (β * x) + (-x) * φ (β * (-x))) ∂μ`.
3. The combined integrand is nonnegative everywhere and strictly positive on `{0}ᶜ`, which has
   `μ`-measure `1 > 0` because `μ` is a probability measure with `μ {0} = 0`.
-/

namespace OMA.P_mo_273394

open MeasureTheory ProbabilityTheory

private lemma gaussianPDF_zero_one_neg (x : ℝ) :
    gaussianPDF 0 1 (-x) = gaussianPDF 0 1 x := by
  simp [gaussianPDF, gaussianPDFReal]

private lemma gaussianReal_std_map_neg :
    Measure.map (fun x : ℝ => -x) (gaussianReal 0 1) = gaussianReal 0 1 := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  rw [← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs]
  have hmp : MeasurePreserving (fun x : ℝ => -x) (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  have hmeas : Measurable (s.indicator (gaussianPDF 0 1)) :=
    (measurable_gaussianPDF 0 1).indicator hs
  rw [← hmp.lintegral_comp hmeas]
  refine lintegral_congr (fun x => ?_)
  by_cases hx : -x ∈ s
  · rw [Set.indicator_of_mem (show x ∈ Neg.neg ⁻¹' s from hx), Set.indicator_of_mem hx,
      gaussianPDF_zero_one_neg]
  · rw [Set.indicator_of_notMem (show x ∉ Neg.neg ⁻¹' s from hx), Set.indicator_of_notMem hx]

private lemma gaussianReal_std_singleton_zero :
    gaussianReal 0 1 ({0} : Set ℝ) = 0 := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (measurableSet_singleton 0)]
  exact setLIntegral_measure_zero _ _ Real.volume_singleton

end OMA.P_mo_273394

/-- Complete proof of `OMA.S_mo_273394.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_273394.main := by
  intro φ hφ β hβ hint
  open OMA.P_mo_273394 MeasureTheory ProbabilityTheory in
  set μ : Measure ℝ := gaussianReal 0 1
  let e := MeasurableEquiv.neg ℝ
  have hmp : MeasurePreserving e μ μ :=
    ⟨e.measurable, gaussianReal_std_map_neg⟩
  have hint_neg : Integrable (fun x : ℝ => (-x) * φ (β * (-x))) μ := by
    simpa [Function.comp_def, e] using (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint
  have heq : ∫ x, (-x) * φ (β * (-x)) ∂μ = ∫ x, x * φ (β * x) ∂μ := by
    simpa [Function.comp_def, e] using hmp.integral_comp' (fun x : ℝ => x * φ (β * x))
  let g : ℝ → ℝ := fun x => x * φ (β * x) + (-x) * φ (β * (-x))
  have hg_int : Integrable g μ := hint.add hint_neg
  have hg_sum : ∫ x, g x ∂μ = 2 * ∫ x, x * φ (β * x) ∂μ := by
    dsimp [g]
    rw [integral_add hint hint_neg, heq, two_mul]
  have hg_pos_ne : ∀ x : ℝ, x ≠ 0 → 0 < g x := by
    intro x hx
    have hg_eq : g x = x * (φ (β * x) - φ (-(β * x))) := by
      dsimp [g]
      ring
    rw [hg_eq]
    rcases lt_or_gt_of_ne hx with hx_lt | hx_gt
    · have hneg : 0 < -(β * x) := by nlinarith
      have hcmp : φ (β * x) < φ (-(β * x)) := by
        have h1 := hφ (-(β * x)) hneg
        simpa using h1
      exact mul_pos_of_neg_of_neg hx_lt (sub_neg.mpr hcmp)
    · have hpos : 0 < β * x := mul_pos hβ hx_gt
      have hcmp : φ (-(β * x)) < φ (β * x) := hφ (β * x) hpos
      exact mul_pos hx_gt (sub_pos.mpr hcmp)
  have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [g]
    · exact (hg_pos_ne x hx).le
  have hsupp : Function.support g = ({(0 : ℝ)} : Set ℝ)ᶜ := by
    ext x
    simp only [Function.mem_support, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · intro hne hx0
      subst hx0
      simp [g] at hne
    · intro hx
      exact (hg_pos_ne x hx).ne'
  have hsupp_pos : 0 < μ (Function.support g) := by
    rw [hsupp, measure_compl (measurableSet_singleton 0) (measure_ne_top μ _),
      gaussianReal_std_singleton_zero, measure_univ, tsub_zero]
    exact zero_lt_one
  have hI2 : 0 < ∫ x, g x ∂μ :=
    (integral_pos_iff_support_of_nonneg hg_nonneg hg_int).mpr hsupp_pos
  linarith
