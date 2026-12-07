import OMAStatements.S_mo_477100

namespace OMA.S_mo_477100

open MeasureTheory Set Metric Filter
open scoped ContDiff

private theorem bessel_subst (s : ℝ) : besselKOne s =
    ∫ t in Ioi (0 : ℝ), Real.exp (-s * Real.sqrt (1 + t ^ 2)) := by
  have hImage : Real.sinh '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact Real.sinh_pos_iff.mpr ht
    · intro hx
      exact ⟨Real.arsinh x, Real.arsinh_pos_iff.mpr hx, Real.sinh_arsinh x⟩
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ))
    (f := Real.sinh) (f' := Real.cosh)
    measurableSet_Ioi (fun t _ => (Real.hasDerivAt_sinh t).hasDerivWithinAt)
    Real.sinh_injective.injOn (fun t => Real.exp (-s * Real.sqrt (1 + t ^ 2)))
  rw [hImage] at h
  refine Eq.trans ?_ h.symm
  unfold besselKOne
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [smul_eq_mul, ← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos t).le,
    abs_of_pos (Real.cosh_pos t)]
  exact mul_comm _ _

private theorem bessel_lower {s : ℝ} (hs : 0 < s) :
    Real.exp (-s) / s ≤ besselKOne s := by
  have hneg : -s < 0 := neg_neg_of_pos hs
  have hExp := integrableOn_exp_mul_Ioi hneg 0
  have hSqrt : IntegrableOn (fun t : ℝ => Real.exp (-s * Real.sqrt (1 + t ^ 2))) (Ioi 0) := by
    refine Integrable.mono' hExp ((show Continuous (fun t : ℝ =>
      Real.exp (-s * Real.sqrt (1 + t ^ 2))) by fun_prop).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 ≤ t := ht.le
    have hle : t ≤ Real.sqrt (1 + t ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      linarith
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hle hneg.le)
  have hLower : (fun t : ℝ => Real.exp (-s) * Real.exp (-s * t)) ≤ᵐ[volume.restrict (Ioi 0)]
      (fun t : ℝ => Real.exp (-s * Real.sqrt (1 + t ^ 2))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 ≤ t := ht.le
    have hle : Real.sqrt (1 + t ^ 2) ≤ 1 + t := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by linarith, by nlinarith⟩
    change Real.exp (-s) * Real.exp (-s * t) ≤ _
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      -s + -s * t = -s * (1 + t) := by ring
      _ ≤ -s * Real.sqrt (1 + t ^ 2) := mul_le_mul_of_nonpos_left hle hneg.le
  have h := integral_mono_ae (hExp.const_mul (Real.exp (-s))) hSqrt hLower
  rw [integral_const_mul, integral_exp_mul_Ioi hneg 0] at h
  rw [bessel_subst]
  simpa [div_eq_mul_inv] using h

private theorem inv_sq_not_integrable (r : ℝ) (hr : 0 < r) :
    ¬ IntegrableOn (fun w : ℂ => (‖w‖ ^ 2)⁻¹) (ball 0 r) := by
  intro hi
  have hh := (integrableOn_fun_norm_addHaar (μ := (volume : Measure ℂ))
    (f := fun t : ℝ => (t ^ 2)⁻¹)).mp hi
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul] at hh
  have hInv : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioo 0 r) := by
    refine hh.congr_fun (fun t ht => ?_) measurableSet_Ioo
    rw [Real.rpow_neg_one]
    have hz : t ≠ 0 := ne_of_gt ht.1
    field_simp
  have hlt := (intervalIntegral.integrableOn_Ioo_rpow_iff hr).mp hInv
  exact (lt_irrefl _ hlt)

private theorem norm_kernel (z w : ℂ) : ‖kernel z w‖ = |besselKOne (‖z - w‖ ^ 2)| := by
  have phase : ‖Complex.exp (Complex.I * ((z * star w).im : ℂ))‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  rw [kernel, norm_mul, phase, mul_one, Complex.norm_real, Real.norm_eq_abs]

private theorem fails_at_nonzero (z : ℂ) (f : ℂ → ℂ) (hf : ContinuousAt f z) (h0 : f z ≠ 0) :
    ¬ Integrable (fun w => kernel z w * f w) volume := by
  intro hi
  have hp : 0 < ‖f z‖ / 2 := half_pos (norm_pos_iff.mpr h0)
  obtain ⟨δ, hδ, close⟩ := Metric.continuousAt_iff.mp hf _ hp
  let r := min δ 1
  have hr : 0 < r := lt_min hδ zero_lt_one
  let c := Real.exp (-1) * (‖f z‖ / 2)
  have hc : 0 < c := mul_pos (Real.exp_pos _) hp
  have htranslated : Integrable (fun w => kernel z (z + w) * f (z + w)) volume :=
    (measurePreserving_add_left (volume : Measure ℂ) z).integrable_comp_of_integrable hi
  apply inv_sq_not_integrable r hr
  refine Integrable.mono' (htranslated.norm.integrableOn.const_mul c⁻¹)
    ((continuous_norm.measurable.pow_const 2).inv.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  change ‖(‖w‖ ^ 2)⁻¹‖ ≤ c⁻¹ * ‖kernel z (z + w) * f (z + w)‖
  by_cases hz : w = 0
  · simp [hz]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hw' : ‖w‖ < r := mem_ball_zero_iff.mp hw
  have hw1 : ‖w‖ < 1 := hw'.trans_le (min_le_right _ _)
  have hwδ : dist (z + w) z < δ := by
    simpa [dist_eq_norm, add_sub_cancel_left] using hw'.trans_le (min_le_left δ 1)
  have hfclose : dist (f (z + w)) (f z) < ‖f z‖ / 2 := close hwδ
  have hfsize : ‖f z‖ / 2 ≤ ‖f (z + w)‖ := by
    have h := norm_sub_norm_le (f z) (f (z + w))
    rw [← dist_eq_norm, dist_comm] at h
    linarith
  have hrw : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hrw1 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  have hdist : ‖z - (z + w)‖ = ‖w‖ := by simp
  have lower : Real.exp (-1) * (‖w‖ ^ 2)⁻¹ ≤ ‖kernel z (z + w)‖ := by
    rw [norm_kernel, hdist]
    have h := bessel_lower hrw
    have hstep : Real.exp (-1) * (‖w‖ ^ 2)⁻¹ ≤ Real.exp (-(‖w‖ ^ 2)) / (‖w‖ ^ 2) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hrw1)) (inv_nonneg.mpr hrw.le)
    exact hstep.trans (h.trans (le_abs_self _))
  have hmul := mul_le_mul lower hfsize hp.le (norm_nonneg _)
  rw [← norm_mul] at hmul
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hrw.le), mul_comm c⁻¹, ← div_eq_mul_inv]
  apply (le_div_iff₀ hc).2
  convert hmul using 1
  unfold c
  ring

private theorem disk_witness :
    ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      Function.support f ⊆ ball 0 1 ∧ (∀ z : ℂ, ‖z‖ ≤ 1 / 2 → f z = 1) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ¬ Integrable (fun w => kernel z w * f w) volume := by
  let b : ContDiffBump (0 : ℂ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  let f : ℂ → ℂ := fun z => (b z : ℂ)
  have hs : Function.support f = Function.support b := by
    ext z
    simp [f, Function.mem_support]
  have hd : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hone (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) : f z = 1 := by
    change (b z : ℂ) = 1
    rw [b.one_of_mem_closedBall (by simpa [b, dist_zero_right] using hz)]
    norm_num
  refine ⟨f, hd, ?_, ?_, hone, fun z hz =>
    fails_at_nonzero z f hd.continuous.continuousAt (by rw [hone z hz]; exact one_ne_zero)⟩
  · change IsCompact (closure (Function.support f))
    rw [hs]
    exact b.hasCompactSupport
  · rw [hs, b.support_eq]
    exact ball_subset_ball (by norm_num [b])

theorem result :
    (∀ z : ℂ, ∀ f : ℂ → ℂ, ContinuousAt f z → f z ≠ 0 →
      ¬ Integrable (fun w => kernel z w * f w) volume) ∧
    (∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      Function.support f ⊆ Metric.ball 0 1 ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 / 2 → f z = 1) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ¬ Integrable (fun w => kernel z w * f w) volume) :=
  ⟨fails_at_nonzero, disk_witness⟩

end OMA.S_mo_477100

theorem OMA.solution : type_of% @OMA.S_mo_477100.main := OMA.S_mo_477100.result
