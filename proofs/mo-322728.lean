import OMAStatements.S_mo_322728

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

private theorem gaussian_exp_square (s : ℝ) (hs : s < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (s * x^2)) (gaussianReal 0 1) ∧
    (∫ x : ℝ, Real.exp (s * x^2) ∂gaussianReal 0 1) =
      Real.sqrt (Real.pi / (1 / 2 - s)) / Real.sqrt (2 * Real.pi) := by
  have hfun (x : ℝ) : gaussianPDFReal 0 1 x * Real.exp (s * x^2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - s) * x^2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  constructor
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
    apply (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun x => (gaussianPDF_lt_top (μ := 0) (v := 1) (x := x)))).2
    simp only [toReal_gaussianPDF, smul_eq_mul, hfun]
    exact (integrable_exp_neg_mul_sq (sub_pos.mpr hs)).const_mul _
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, hfun, integral_const_mul, integral_gaussian]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_322728.main := by
  intro d δ p q _ hpq hs μ a ha hunit
  let f (x : Fin d → ℝ) := Real.exp (δ * ∑ i, (x i)^2)
  have hf : AEStronglyMeasurable f μ := by
    apply Continuous.aestronglyMeasurable
    dsimp [f]
    fun_prop
  have hpt (x : Fin d → ℝ) :
      f x ^ p = ∏ i, Real.exp ((p * δ) * (x i)^2) := by
    rw [show f x = Real.exp (δ * ∑ i, (x i)^2) from rfl, ← Real.exp_mul,
      ← Real.exp_sum, ← Finset.mul_sum]
    congr 1
    ring
  obtain ⟨hgi, hge⟩ := gaussian_exp_square (p * δ) hs
  have hfi : Integrable (fun x => f x ^ p) μ := by
    simp_rw [hpt]
    exact Integrable.fintype_prod_dep (fun _ => hgi)
  have hfLp : MemLp f (ENNReal.ofReal p) μ := by
    apply (integrable_norm_rpow_iff hf (by simp [hpq.pos]) (by simp)).mp
    simpa only [f, Real.norm_of_nonneg (Real.exp_nonneg _), ENNReal.toReal_ofReal hpq.nonneg] using hfi
  haveI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have haq : MemLp a (ENNReal.ofReal q) μ := MemLp.of_bound ha 1 (by
    filter_upwards [hunit] with x hx
    exact (Real.norm_of_nonneg hx.1).trans_le hx.2)
  have hai : Integrable a μ := memLp_one_iff_integrable.mp (MemLp.of_bound ha 1 (by
    filter_upwards [hunit] with x hx
    exact (Real.norm_of_nonneg hx.1).trans_le hx.2))
  have haq_nonneg : 0 ≤ ∫ x, a x ^ q ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hunit] with x hx
    exact Real.rpow_nonneg hx.1 _
  have haq_le : (∫ x, a x ^ q ∂μ) ≤ ∫ x, a x ∂μ := by
    refine integral_mono_ae ?_ hai ?_
    · have h := haq.integrable_norm_rpow (by simp [hpq.symm.pos]) (by simp)
      refine h.congr ?_
      filter_upwards [hunit] with x hx
      simp [Real.norm_of_nonneg hx.1, ENNReal.toReal_ofReal hpq.symm.nonneg]
    · filter_upwards [hunit] with x hx
      simpa using Real.rpow_le_rpow_of_exponent_ge' hx.1 hx.2 zero_le_one (Real.holderConjugate_iff.mp hpq.symm).1.le
  have hgMoment : (∫ x, f x ^ p ∂μ) =
      (Real.sqrt (Real.pi / (1 / 2 - p * δ)) / Real.sqrt (2 * Real.pi)) ^ d := by
    simp_rw [hpt]
    change (∫ x : Fin d → ℝ, ∏ i, Real.exp ((p * δ) * (x i)^2)
      ∂Measure.pi (fun _ => gaussianReal 0 1)) = _
    rw [integral_fintype_prod_eq_prod (fun (_ : Fin d) (t : ℝ) => Real.exp ((p * δ) * t^2))]
    simp [hge, div_pow]
  calc
    _ ≤ (∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, a x ^ q ∂μ) ^ (1 / q) :=
      integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ fun _ => Real.exp_nonneg _)
        (hunit.mono fun _ hx => hx.1) hfLp haq
    _ ≤ _ := by
      rw [hgMoment]
      apply mul_le_mul_of_nonneg_left
      · exact Real.rpow_le_rpow haq_nonneg haq_le (one_div_nonneg.mpr hpq.symm.nonneg)
      · positivity
