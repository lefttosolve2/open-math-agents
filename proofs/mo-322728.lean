import OMAStatements.S_mo_322728

/-!
# Hölder bound for Gaussian quadratic exponential moments against `[0, 1]`-valued weights

-- Credit: @Oceanswave

Applying Hölder's inequality (`integral_mul_le_Lp_mul_Lq_of_nonneg`) to
`f x = exp (δ * ∑ i, (x i)^2)` and `a x ∈ [0, 1]` under the `d`-fold standard Gaussian product
measure `μ`, the `L^p` factor factorizes via `integral_fintype_prod_eq_pow` into `d` copies of the
1D Gaussian integral `∫ t, exp (p * δ * t^2) dN(0,1) = √(π / (1/2 - p * δ)) / √(2 * π)`, while
`0 ≤ a ≤ 1` and `1 ≤ q` imply `a^q ≤ a` a.e., bounding the `L^q` factor by `(∫ a dμ)^(1 / q)`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_322728.main := by
  intro d δ p q _ hpq hpδ
  dsimp only
  set μ : Measure (Fin d → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
  intro a ha_meas ha_mem
  have hp_pos : 0 < p := hpq.left_pos
  have hq_pos : 0 < q := hpq.right_pos
  have hq_one_le : 1 ≤ q := hpq.symm.lt.le
  let f : (Fin d → ℝ) → ℝ := fun x => Real.exp (δ * ∑ i : Fin d, (x i) ^ 2)
  let g1 : ℝ → ℝ := fun t => Real.exp (p * δ * t ^ 2)
  let b : ℝ := 1 / 2 - p * δ
  have hb : 0 < b := by
    dsimp only [b]
    linarith
  have hfp : ∀ x : Fin d → ℝ, f x ^ p = ∏ i : Fin d, g1 (x i) := by
    intro x
    dsimp only [f, g1]
    rw [← Real.exp_mul, ← Real.exp_sum]
    congr 1
    rw [mul_comm, ← mul_assoc, Finset.mul_sum]
  have h1d_eq : ∀ t : ℝ,
      gaussianPDFReal 0 1 t • g1 t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-b * t ^ 2) := by
    intro t
    simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, g1]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    dsimp only [b]
    ring
  have hg1_int : Integrable g1 (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
        (ae_of_all _ (fun _ => gaussianPDF_lt_top))]
    have hfun : (fun t : ℝ => (gaussianPDF 0 1 t).toReal • g1 t) =
        fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-b * t ^ 2) := by
      ext t
      rw [toReal_gaussianPDF, h1d_eq t]
    rw [hfun]
    exact (integrable_exp_neg_mul_sq hb).const_mul _
  have hg1_val : ∫ t, g1 t ∂(gaussianReal 0 1) =
      Real.sqrt (Real.pi / (1 / 2 - p * δ)) / Real.sqrt (2 * Real.pi) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hfun : (fun t : ℝ => gaussianPDFReal 0 1 t • g1 t) =
        fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-b * t ^ 2) := funext h1d_eq
    rw [hfun, integral_const_mul, integral_gaussian, mul_comm, ← div_eq_mul_inv]
  have hf_cont : Continuous f :=
    Real.continuous_exp.comp
      (continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2))
  have hfp_int : Integrable (fun x => f x ^ p) μ := by
    have hfun : (fun x => f x ^ p) = fun x => ∏ i : Fin d, g1 (x i) := funext hfp
    rw [hfun]
    exact Integrable.fintype_prod (fun _ => hg1_int)
  have hf_memLp : MemLp f (ENNReal.ofReal p) μ := by
    rw [← integrable_norm_rpow_iff hf_cont.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top]
    have hfun : (fun x => ‖f x‖ ^ (ENNReal.ofReal p).toReal) = fun x => f x ^ p := by
      ext x
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ENNReal.toReal_ofReal hp_pos.le]
    rwa [hfun]
  have hfp_val : ∫ x, f x ^ p ∂μ =
      (Real.sqrt (Real.pi / (1 / 2 - p * δ)) / Real.sqrt (2 * Real.pi)) ^ d := by
    have hfun : (fun x => f x ^ p) = fun x => ∏ i : Fin d, g1 (x i) := funext hfp
    dsimp only [μ]
    rw [hfun, integral_fintype_prod_eq_pow, Fintype.card_fin, hg1_val]
  have ha_nonneg : 0 ≤ᵐ[μ] a := ha_mem.mono (fun _ hx => hx.1)
  have ha_memLp : MemLp a (ENNReal.ofReal q) μ :=
    memLp_of_bounded ha_mem ha_meas (ENNReal.ofReal q)
  have ha_int : Integrable a μ :=
    memLp_one_iff_integrable.mp (memLp_of_bounded ha_mem ha_meas 1)
  have haq_int : Integrable (fun x => a x ^ q) μ := by
    have h1 := ha_memLp.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
    refine h1.congr ?_
    filter_upwards [ha_nonneg] with x hx
    rw [Real.norm_of_nonneg hx, ENNReal.toReal_ofReal hq_pos.le]
  have haq_le : ∫ x, a x ^ q ∂μ ≤ ∫ x, a x ∂μ := by
    refine integral_mono_ae haq_int ha_int ?_
    filter_upwards [ha_mem] with x hx
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' hx.1 hx.2 zero_le_one hq_one_le
  have haq_nonneg : 0 ≤ ∫ x, a x ^ q ∂μ :=
    integral_nonneg_of_ae (ha_nonneg.mono fun _ hx => Real.rpow_nonneg hx q)
  have haq_rpow : (∫ x, a x ^ q ∂μ) ^ (1 / q) ≤ (∫ x, a x ∂μ) ^ (1 / q) :=
    Real.rpow_le_rpow haq_nonneg haq_le (by positivity)
  have hholder : ∫ x, f x * a x ∂μ ≤ (∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, a x ^ q ∂μ) ^ (1 / q) :=
    integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ fun _ => (Real.exp_pos _).le)
      ha_nonneg hf_memLp ha_memLp
  rw [hfp_val] at hholder
  exact hholder.trans (mul_le_mul_of_nonneg_left haq_rpow (Real.rpow_nonneg (by positivity) _))
