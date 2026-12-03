import OMAStatements.S_mo_322728
import Mathlib

namespace OMA.P_mo_322728

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Hölder's inequality for the product standard Gaussian measure `μ = N(0, 1)^d`,
combining `∫ exp(p δ x²) dN(0,1) = √(π / (1/2 - p δ)) / √(2π)` with `a x ^ q ≤ a x`
for `a x ∈ [0, 1]` and `q ≥ 1`. -/
theorem solution : ∀ (d : ℕ) (δ p q : ℝ), 0 < δ → p.HolderConjugate q →
    p * δ < 1 / 2 →
    let μ : Measure (Fin d → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
    ∀ a : (Fin d → ℝ) → ℝ, AEStronglyMeasurable a μ →
      (∀ᵐ x ∂μ, a x ∈ Set.Icc (0 : ℝ) 1) →
      (∫ x, Real.exp (δ * ∑ i, (x i)^2) * a x ∂μ) ≤
        ((Real.sqrt (Real.pi / (1 / 2 - p * δ)) / Real.sqrt (2 * Real.pi)) ^ d) ^ (1 / p) *
        (∫ x, a x ∂μ) ^ (1 / q) := by
  intro d δ p q hδ hpq hpδ μ a ha_meas ha_Icc
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hq_ge1 : 1 ≤ q := le_of_lt hpq.symm.lt
  have hα_pos : 0 < 1 / 2 - p * δ := by linarith
  -- Step 1: 1D Gaussian moment `∫ t, exp (p * δ * t ^ 2) ∂(gaussianReal 0 1)`.
  let g1 : ℝ → ℝ := fun t => Real.exp (p * δ * t ^ 2)
  have hg1_int : Integrable g1 (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    have hfun : (fun t : ℝ => g1 t * (gaussianPDF 0 1 t).toReal) =
        fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - p * δ) * t ^ 2) := by
      ext t
      rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t),
        gaussianPDFReal_def]
      dsimp only [g1]
      simp only [sub_zero, NNReal.coe_one, mul_one]
      rw [mul_comm (Real.exp (p * δ * t ^ 2)), mul_assoc, ← Real.exp_add]
      congr 2; ring
    have heq' : (fun t : ℝ => (gaussianPDF 0 1 t).toReal • g1 t) =
        fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - p * δ) * t ^ 2) := by
      ext t; rw [smul_eq_mul, mul_comm]; exact congrFun hfun t
    rw [show (fun x => g1 x * (gaussianPDF 0 1 x).toReal) = _ from hfun]
    exact (integrable_exp_neg_mul_sq hα_pos).const_mul _
  have hg1_val : ∫ t, g1 t ∂(gaussianReal 0 1) =
      Real.sqrt (Real.pi / (1 / 2 - p * δ)) / Real.sqrt (2 * Real.pi) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hfun : (fun t : ℝ => gaussianPDFReal 0 1 t • g1 t) =
        fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - p * δ) * t ^ 2) := by
      ext t
      rw [smul_eq_mul, gaussianPDFReal_def]
      dsimp only [g1]
      simp only [sub_zero, NNReal.coe_one, mul_one]
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hfun, integral_const_mul, integral_gaussian (1 / 2 - p * δ)]
    ring
  -- Step 2: `f x = exp (δ * ∑ (x i)^2)` satisfies `f x ^ p = ∏ i, g1 (x i)`.
  let f : (Fin d → ℝ) → ℝ := fun x => Real.exp (δ * ∑ i : Fin d, (x i) ^ 2)
  have hfp_eq : (fun x : Fin d → ℝ => f x ^ p) = fun x => ∏ i : Fin d, g1 (x i) := by
    ext x
    dsimp only [f, g1]
    rw [← Real.exp_mul, ← Real.exp_sum, Finset.mul_sum, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hfp_int : Integrable (fun x => f x ^ p) μ := by
    rw [hfp_eq]
    dsimp only [μ]
    exact Integrable.fintype_prod (μ := fun (_ : Fin d) => gaussianReal 0 1)
      (f := fun (_ : Fin d) => g1) (fun _ => hg1_int)
  have hfp_val : ∫ x, f x ^ p ∂μ =
      (Real.sqrt (Real.pi / (1 / 2 - p * δ)) / Real.sqrt (2 * Real.pi)) ^ d := by
    rw [hfp_eq]
    dsimp only [μ]
    rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin d) => g1)]
    simp [hg1_val, div_pow]
  -- Step 3: `f` is in `L^p(μ)` and `a` is in `L^q(μ)`.
  have hf_memLp : MemLp f (ENNReal.ofReal p) μ := by
    have hf_meas : AEStronglyMeasurable f μ := by
      have hcont : Continuous f := by dsimp only [f]; fun_prop
      exact hcont.aestronglyMeasurable
    rw [← integrable_norm_rpow_iff hf_meas (ENNReal.ofReal_ne_zero_iff.mpr hp_pos) ENNReal.ofReal_ne_top]
    rw [ENNReal.toReal_ofReal (le_of_lt hp_pos)]
    have hnorm : (fun x => ‖f x‖ ^ p) = fun x => f x ^ p := by
      ext x; rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
    rw [hnorm]
    exact hfp_int
  have ha_memLp : MemLp a (ENNReal.ofReal q) μ := by
    refine MemLp.of_bound ha_meas 1 ?_
    filter_upwards [ha_Icc] with x hx
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2
  -- Step 4: Apply Hölder's inequality!
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun x => le_of_lt (Real.exp_pos _))
    (ha_Icc.mono fun x hx => hx.1)
    hf_memLp ha_memLp
  -- Step 5: Bound `∫ a x ^ q ≤ ∫ a x` using `a x ∈ [0, 1]` and `q ≥ 1`.
  have haq_le : ∫ x, a x ^ q ∂μ ≤ ∫ x, a x ∂μ := by
    have ha_int : Integrable a μ := ha_memLp.integrable (by
      rw [ENNReal.one_le_ofReal]; exact hq_ge1)
    have haq_int : Integrable (fun x => a x ^ q) μ := by
      have h1 := (integrable_norm_rpow_iff ha_meas (ENNReal.ofReal_ne_zero_iff.mpr hq_pos)
        ENNReal.ofReal_ne_top).mpr ha_memLp
      rw [ENNReal.toReal_ofReal (le_of_lt hq_pos)] at h1
      refine h1.congr ?_
      filter_upwards [ha_Icc] with x hx
      rw [Real.norm_of_nonneg hx.1]
    refine integral_mono_ae haq_int ha_int ?_
    filter_upwards [ha_Icc] with x hx
    exact Real.rpow_le_self_of_le_one hx.1 hx.2 hq_ge1
  have hq_nonneg : 0 ≤ ∫ x, a x ^ q ∂μ :=
    integral_nonneg_of_ae (ha_Icc.mono fun x hx => Real.rpow_nonneg hx.1 q)
  have hpow_le : (∫ x, a x ^ q ∂μ) ^ (1 / q) ≤ (∫ x, a x ∂μ) ^ (1 / q) :=
    Real.rpow_le_rpow hq_nonneg haq_le (by positivity)
  have hbase_nonneg : 0 ≤ (∫ x, f x ^ p ∂μ) ^ (1 / p) :=
    Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (le_of_lt (Real.exp_pos _)) p) _
  calc ∫ x, f x * a x ∂μ
      ≤ (∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, a x ^ q ∂μ) ^ (1 / q) := hholder
    _ ≤ (∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, a x ∂μ) ^ (1 / q) :=
        mul_le_mul_of_nonneg_left hpow_le hbase_nonneg
    _ = ((Real.sqrt (Real.pi / (1 / 2 - p * δ)) / Real.sqrt (2 * Real.pi)) ^ d) ^ (1 / p) *
        (∫ x, a x ∂μ) ^ (1 / q) := by rw [hfp_val]

end OMA.P_mo_322728

theorem OMA.solution : type_of% @OMA.S_mo_322728.main :=
  OMA.P_mo_322728.solution
