import OMAStatements.S_mo_437064
import Mathlib

namespace OMA.X_mo_437064
open Set MeasureTheory ProbabilityTheory OMA.S_mo_437064 Real
open scoped ENNReal NNReal

theorem real_key (v : ℝ≥0) (hv : v ≠ 0) (d x : ℝ) :
    gaussianPDFReal 0 v x * gaussianPDFReal 0 v (x + d) =
      gaussianPDFReal 0 (2 * v) d * gaussianPDFReal (-d / 2) (v / 2) x := by
  have hv' : (0 : ℝ) < v := by positivity
  simp only [gaussianPDFReal]
  push_cast
  have hpre : (√(2 * π * (v : ℝ)))⁻¹ * (√(2 * π * (v : ℝ)))⁻¹ =
      (√(2 * π * (2 * (v : ℝ))))⁻¹ * (√(2 * π * ((v : ℝ) / 2)))⁻¹ := by
    rw [← mul_inv, ← mul_inv, Real.mul_self_sqrt (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [show 2 * π * (2 * (v : ℝ)) * (2 * π * ((v : ℝ) / 2)) = (2 * π * v) ^ 2 by ring]
    rw [Real.sqrt_sq (by positivity)]
  have hexp : rexp (-(x - 0) ^ 2 / (2 * (v : ℝ))) * rexp (-(x + d - 0) ^ 2 / (2 * (v : ℝ))) =
      rexp (-(d - 0) ^ 2 / (2 * (2 * (v : ℝ)))) * rexp (-(x - -d / 2) ^ 2 / (2 * ((v : ℝ) / 2))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  calc (√(2 * π * (v : ℝ)))⁻¹ * rexp (-(x - 0) ^ 2 / (2 * (v : ℝ))) *
        ((√(2 * π * (v : ℝ)))⁻¹ * rexp (-(x + d - 0) ^ 2 / (2 * (v : ℝ))))
      = ((√(2 * π * (v : ℝ)))⁻¹ * (√(2 * π * (v : ℝ)))⁻¹) *
        (rexp (-(x - 0) ^ 2 / (2 * (v : ℝ))) * rexp (-(x + d - 0) ^ 2 / (2 * (v : ℝ)))) := by ring
    _ = _ := by rw [hpre, hexp]; ring

theorem ennreal_key (v : ℝ≥0) (hv : v ≠ 0) (d x : ℝ) :
    gaussianPDF 0 v x * gaussianPDF 0 v (x + d) =
      gaussianPDF 0 (2 * v) d * gaussianPDF (-d / 2) (v / 2) x := by
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), real_key v hv d x]

theorem cdf_mono (v : ℝ≥0) : Monotone (cdf v) := fun a b hab =>
  measure_mono (Set.Iic_subset_Iic.mpr hab)

theorem cdf_le_one (v : ℝ≥0) (s : ℝ) : cdf v s ≤ 1 := prob_le_one

end OMA.X_mo_437064

open OMA.X_mo_437064 OMA.S_mo_437064 Set MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_437064.main := by
  intro v hv r d
  simp only []
  have hmeasf : Measurable (fun x : ℝ => cdf v (x + d) ^ r) :=
    ((cdf_mono v).measurable.comp (measurable_id.add_const d)).pow_const r
  have hC : ((r + 1 : ℕ) : ENNReal) * gaussianPDF 0 (2 * v) d ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) gaussianPDF_ne_top
  have hv2 : v / 2 ≠ 0 := by
    intro h; apply hv
    have := congrArg (· * 2) h; simpa using this
  have hmain : OMA.S_mo_437064.convolution v r d = ((r + 1 : ℕ) : ENNReal) * gaussianPDF 0 (2 * v) d *
      ∫⁻ x, cdf v (x + d) ^ r ∂(gaussianReal (-d / 2) (v / 2)) := by
    rw [gaussianReal_of_var_ne_zero _ hv2,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hmeasf,
      ← lintegral_const_mul' _ _ hC]
    unfold OMA.S_mo_437064.convolution
    congr 1
    funext x
    simp only [Pi.mul_apply]
    rw [show gaussianPDF 0 v x * (((r + 1 : ℕ) : ENNReal) * gaussianPDF 0 v (x + d) * cdf v (x + d) ^ r)
        = ((r + 1 : ℕ) : ENNReal) * (gaussianPDF 0 v x * gaussianPDF 0 v (x + d)) * cdf v (x + d) ^ r
        by ring, ennreal_key v hv d x]
    ring
  refine ⟨hmain, fun S hS => ⟨?_, ?_⟩⟩
  · rw [hmain]
    gcongr
    exact Measure.restrict_le_self
  · rw [hmain, ← lintegral_add_compl _ hS, mul_add]
    gcongr
    calc ∫⁻ x in Sᶜ, cdf v (x + d) ^ r ∂(gaussianReal (-d / 2) (v / 2))
        ≤ ∫⁻ x in Sᶜ, 1 ∂(gaussianReal (-d / 2) (v / 2)) :=
          lintegral_mono (fun x => pow_le_one₀ (zero_le) (cdf_le_one v _))
      _ = _ := setLIntegral_one _
