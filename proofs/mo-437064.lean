import OMAStatements.S_mo_437064
import Mathlib

namespace OMA.P437064
open Set MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

lemma pdf_real (v : ℝ≥0) (hv : v ≠ 0) (d x : ℝ) :
    gaussianPDFReal 0 v x * gaussianPDFReal 0 v (x + d) =
      gaussianPDFReal 0 (2 * v) d * gaussianPDFReal (-d / 2) (v / 2) x := by
  have hv' : (0 : ℝ) < v := by positivity
  simp only [gaussianPDFReal, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat]
  have e1 : rexp (-(x - 0) ^ 2 / (2 * v)) * rexp (-(x + d - 0) ^ 2 / (2 * v)) =
      rexp (-(d - 0) ^ 2 / (2 * (2 * v))) * rexp (-(x - -d / 2) ^ 2 / (2 * (v / 2))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hA : 0 < 2 * π * (v : ℝ) := by positivity
  have s1 : (√(2 * π * v))⁻¹ * (√(2 * π * v))⁻¹ = (2 * π * v)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hA.le]
  have s2 : (√(2 * π * (2 * v)))⁻¹ * (√(2 * π * (v / 2)))⁻¹ = (2 * π * v)⁻¹ := by
    rw [← mul_inv, ← Real.sqrt_mul (by positivity)]
    have : 2 * π * (2 * (v : ℝ)) * (2 * π * (v / 2)) = (2 * π * v) * (2 * π * v) := by ring
    rw [this, Real.sqrt_mul_self hA.le]
  calc (√(2 * π * v))⁻¹ * rexp (-(x - 0) ^ 2 / (2 * v)) *
        ((√(2 * π * v))⁻¹ * rexp (-(x + d - 0) ^ 2 / (2 * v)))
      = ((√(2 * π * v))⁻¹ * (√(2 * π * v))⁻¹) *
          (rexp (-(x - 0) ^ 2 / (2 * v)) * rexp (-(x + d - 0) ^ 2 / (2 * v))) := by ring
    _ = ((√(2 * π * (2 * v)))⁻¹ * (√(2 * π * (v / 2)))⁻¹) *
          (rexp (-(d - 0) ^ 2 / (2 * (2 * v))) * rexp (-(x - -d / 2) ^ 2 / (2 * (v / 2)))) := by
        rw [s1, s2, e1]
    _ = _ := by ring

lemma pdf_enn (v : ℝ≥0) (hv : v ≠ 0) (d x : ℝ) :
    gaussianPDF 0 v x * gaussianPDF 0 v (x + d) =
      gaussianPDF 0 (2 * v) d * gaussianPDF (-d / 2) (v / 2) x := by
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), pdf_real v hv d x]

lemma cdf_le_one (v : ℝ≥0) (s : ℝ) : OMA.S_mo_437064.cdf v s ≤ 1 := by
  unfold OMA.S_mo_437064.cdf
  exact prob_le_one

end OMA.P437064

open Set MeasureTheory ProbabilityTheory in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_437064.main := by
  intro v hv r d ν C f
  have hv2 : v / 2 ≠ 0 := by
    intro h; apply hv; simpa using h
  have hCtop : C ≠ ⊤ := by
    simp only [C, OMA.S_mo_437064.convolution, gaussianPDF]
    exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  have hmain : OMA.S_mo_437064.convolution v r d = C * (∫⁻ x, f x ∂ν) := by
    have hν : ν = volume.withDensity (gaussianPDF (-d / 2) (v / 2)) :=
      gaussianReal_of_var_ne_zero _ hv2
    rw [hν, lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (measurable_gaussianPDF _ _) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      ← lintegral_const_mul' _ _ hCtop]
    unfold OMA.S_mo_437064.convolution
    congr 1
    funext x
    have h := OMA.P437064.pdf_enn v hv d x
    simp only [Pi.mul_apply, C, f]
    calc gaussianPDF 0 v x * (((r + 1 : ℕ) : ℝ≥0∞) * gaussianPDF 0 v (x + d) *
          OMA.S_mo_437064.cdf v (x + d) ^ r)
        = ((r + 1 : ℕ) : ℝ≥0∞) * (gaussianPDF 0 v x * gaussianPDF 0 v (x + d)) *
          OMA.S_mo_437064.cdf v (x + d) ^ r := by ring
      _ = _ := by rw [h]; ring
  refine ⟨hmain, fun S hS => ⟨?_, ?_⟩⟩
  · rw [hmain]
    exact mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le
  · rw [hmain, ← lintegral_add_compl _ hS, mul_add]
    refine add_le_add le_rfl ?_
    gcongr
    calc ∫⁻ x in Sᶜ, f x ∂ν ≤ ∫⁻ x in Sᶜ, 1 ∂ν :=
          lintegral_mono fun x => pow_le_one₀ (zero_le) (OMA.P437064.cdf_le_one v (x + d))
      _ = ν Sᶜ := by simp
