import OMAStatements.S_mo_322728
import Mathlib

namespace OMA.S_mo_322728.Pf

open MeasureTheory ProbabilityTheory Real

theorem one_dim (c : ℝ) (hc : c < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (c * x ^ 2)) (gaussianReal 0 1) ∧
    ∫ x, Real.exp (c * x ^ 2) ∂(gaussianReal 0 1) =
      Real.sqrt (Real.pi / (1 / 2 - c)) / Real.sqrt (2 * Real.pi) := by
  have hb : 0 < 1 / 2 - c := by linarith
  have key : ∀ x : ℝ, gaussianPDFReal 0 1 x * Real.exp (c * x ^ 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - c) * x ^ 2) := by
    intro x
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  constructor
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    refine ((integrable_exp_neg_mul_sq hb).const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr
      (ae_of_all _ fun x => ?_)
    simp only [gaussianPDF, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), key]
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, key]
    rw [integral_const_mul, integral_gaussian]
    ring

end OMA.S_mo_322728.Pf

open MeasureTheory ProbabilityTheory OMA.S_mo_322728.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_322728.main := by
  intro d δ p q hδ hpq hpδ μ a ha_meas ha_bd
  have hp : 0 < p := hpq.pos
  have hq : 0 < q := hpq.symm.pos
  have hq1 : 1 < q := hpq.symm.lt
  obtain ⟨hint1, hval1⟩ := one_dim (p * δ) hpδ
  set f : (Fin d → ℝ) → ℝ := fun x => Real.exp (δ * ∑ i, (x i) ^ 2) with hf
  have hfp : ∀ x, f x ^ p = ∏ i, Real.exp ((p * δ) * (x i) ^ 2) := by
    intro x
    simp only [f]
    rw [← Real.exp_mul, ← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hint : Integrable (fun x : Fin d → ℝ => ∏ i, Real.exp ((p * δ) * (x i) ^ 2)) μ :=
    Integrable.fintype_prod (f := fun _ y => Real.exp ((p * δ) * y ^ 2)) (fun _ => hint1)
  have hval : ∫ x, ∏ i, Real.exp ((p * δ) * (x i) ^ 2) ∂μ =
      (Real.sqrt (Real.pi / (1 / 2 - p * δ)) / Real.sqrt (2 * Real.pi)) ^ d := by
    rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin d) (y : ℝ) => Real.exp ((p * δ) * y ^ 2))]
    simp only [hval1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hf_meas : AEStronglyMeasurable f μ := by
    have : Continuous f := by fun_prop
    exact this.aestronglyMeasurable
  have hfMem : MemLp f (ENNReal.ofReal p) μ := by
    rw [← integrable_norm_rpow_iff hf_meas (by simp [hp]) (by simp), ENNReal.toReal_ofReal hp.le]
    refine hint.congr (ae_of_all _ fun x => ?_)
    simp only
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (hfp x).symm
  have haMem : MemLp a (ENNReal.ofReal q) μ := by
    refine MemLp.of_bound ha_meas 1 ?_
    filter_upwards [ha_bd] with x hx
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have holder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun x => (Real.exp_pos _).le) (by filter_upwards [ha_bd] with x hx; exact hx.1)
    hfMem haMem
  have ha_int : Integrable a μ := by
    refine Integrable.of_bound ha_meas 1 ?_
    filter_upwards [ha_bd] with x hx
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have haq_int : Integrable (fun x => a x ^ q) μ := by
    refine Integrable.of_bound (ha_meas.aemeasurable.pow_const q).aestronglyMeasurable 1 ?_
    filter_upwards [ha_bd] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1 _)]
    exact Real.rpow_le_one hx.1 hx.2 hq.le
  have hmono : ∫ x, a x ^ q ∂μ ≤ ∫ x, a x ∂μ := by
    refine integral_mono_ae haq_int ha_int ?_
    filter_upwards [ha_bd] with x hx
    have := Real.rpow_le_rpow_of_exponent_ge' hx.1 hx.2 zero_le_one hq1.le
    simpa using this
  have hfint : ∫ x, f x ^ p ∂μ =
      (Real.sqrt (Real.pi / (1 / 2 - p * δ)) / Real.sqrt (2 * Real.pi)) ^ d := by
    rw [← hval]
    exact integral_congr_ae (ae_of_all _ hfp)
  rw [hfint] at holder
  refine holder.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
  exact Real.rpow_le_rpow (integral_nonneg_of_ae (by
    filter_upwards [ha_bd] with x hx; exact Real.rpow_nonneg hx.1 _)) hmono (by positivity)
