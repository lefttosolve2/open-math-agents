import OMAStatements.S_mo_368693

open MeasureTheory Filter Set Complex
open scoped Topology Interval NNReal

namespace OMA.X_mo_368693

noncomputable def weight (x : ℝ) : ℝ := (x + 1) * Real.log (x + 1)

noncomputable def integrand (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (z * x - (weight x : ℂ))

noncomputable def ent (z : ℂ) : ℂ := ∫ x in Ioi (0 : ℝ), integrand z x

theorem weight_cont : Continuous weight :=
  Real.continuous_mul_log.comp (continuous_id.add continuous_const)

theorem integrand_cont (z : ℂ) : Continuous (integrand z) :=
  Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).sub
    (Complex.continuous_ofReal.comp weight_cont))

theorem norm_integrand (z : ℂ) (x : ℝ) :
    ‖integrand z x‖ = Real.exp (z.re * x - weight x) := by
  simp [integrand, Complex.norm_exp, Complex.mul_re]

theorem weight_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ weight x := by
  exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))

theorem exponent_bound {z : ℂ} {x M : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M) (hz : z.re ≤ M) :
    z.re * x - weight x ≤ (M + 2) * Real.exp (M + 2) - 2 * x := by
  have hzx := mul_le_mul_of_nonneg_right hz hx
  by_cases hsmall : x ≤ Real.exp (M + 2)
  · have h := mul_le_mul_of_nonneg_left hsmall (by linarith : 0 ≤ M + 2)
    linarith [weight_nonneg hx]
  · have hlog : M + 2 ≤ Real.log (x + 1) := by
      rw [← Real.log_exp (M + 2)]
      exact Real.log_le_log (Real.exp_pos _) (by linarith)
    have h := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ x + 1)
    have hC : 0 ≤ (M + 2) * Real.exp (M + 2) := by positivity
    unfold weight
    linarith

noncomputable def bound (M x : ℝ) : ℝ :=
  Real.exp ((M + 2) * Real.exp (M + 2)) * Real.exp (-x)

theorem bound_integrable (M : ℝ) : IntegrableOn (bound M) (Ioi (0 : ℝ)) :=
  (integrableOn_exp_neg_Ioi _).const_mul _

theorem integrand_bound {z : ℂ} {x M : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M) (hz : z.re ≤ M) :
    ‖integrand z x‖ ≤ bound M x := by
  rw [norm_integrand, bound, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [exponent_bound hx hM hz]

theorem deriv_bound {z : ℂ} {x M : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M) (hz : z.re ≤ M) :
    ‖integrand z x * (x : ℂ)‖ ≤ bound M x := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx, norm_integrand]
  calc
    _ ≤ Real.exp (z.re * x - weight x) * Real.exp x :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp x]) (Real.exp_pos _).le
    _ ≤ bound M x := by
      rw [← Real.exp_add, bound, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [exponent_bound hx hM hz]

theorem integrand_integrable (z : ℂ) : IntegrableOn (integrand z) (Ioi (0 : ℝ)) := by
  apply (bound_integrable |z.re|).mono' (integrand_cont z).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact integrand_bound hx.le (abs_nonneg _) (le_abs_self _)

theorem ent_entire : Differentiable ℂ ent := by
  intro z
  let M := |z.re| + 1
  have hM : 0 ≤ M := by positivity
  have near (w : ℂ) (hw : w ∈ Metric.ball z 1) : w.re ≤ M := by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have ha := Complex.re_le_norm (w - z)
    rw [Complex.sub_re] at ha
    linarith [le_abs_self z.re]
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := integrand) (F' := fun w x => integrand w x * (x : ℂ))
    (Metric.ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall fun w => (integrand_cont w).aestronglyMeasurable)
    (integrand_integrable z)
    (((integrand_cont z).mul Complex.continuous_ofReal).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact fun w hw => deriv_bound hx.le hM (near w hw))
    (bound_integrable M)
    (Eventually.of_forall fun x w _ => by
      simpa [integrand] using (((hasDerivAt_id w).mul_const (x : ℂ)).sub_const (weight x : ℂ)).cexp)
  exact h.2.differentiableAt

theorem norm_ent_left {z : ℂ} (hz : z.re < 0) :
    ‖ent z‖ ≤ (-z.re)⁻¹ := by
  have hm : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      ‖integrand z x‖ ≤ Real.exp (z.re * x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_integrand]
    exact Real.exp_le_exp.mpr (sub_le_self _ (weight_nonneg hx.le))
  calc
    _ ≤ ∫ x in Ioi (0 : ℝ), ‖integrand z x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioi (0 : ℝ), Real.exp (z.re * x) :=
      integral_mono_ae (integrand_integrable z).norm (integrableOn_exp_mul_Ioi hz _) hm
    _ = _ := by rw [integral_exp_mul_Ioi hz]; simp [div_eq_mul_inv]

theorem ent_conj (z : ℂ) : ent (starRingEnd ℂ z) = starRingEnd ℂ (ent z) := by
  rw [ent, ent, ← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp [integrand, ← Complex.exp_conj]

noncomputable def kernel (z w : ℂ) : ℂ :=
  Complex.exp (z * w - (w + 1) * Complex.log (w + 1))

theorem kernel_real (z : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    kernel z (x : ℂ) = integrand z x := by
  simp only [kernel, integrand, weight, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
  rw [Complex.ofReal_log (by linarith : 0 ≤ x + 1), Complex.ofReal_add, Complex.ofReal_one]

theorem kernel_diff (z w : ℂ) (hw : 0 ≤ w.re) : DifferentiableAt ℂ (kernel z) w := by
  have hw' : w + 1 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hinner : DifferentiableAt ℂ (fun u : ℂ => u + 1) w := by fun_prop
  have hlog : DifferentiableAt ℂ (fun u : ℂ => Complex.log (u + 1)) w :=
    (Complex.differentiableAt_log hw').fun_comp' w hinner
  unfold kernel
  fun_prop

theorem kernel_bound (z w : ℂ) (hy : 0 ≤ w.im) :
    ‖kernel z w‖ ≤ Real.exp
      (z.re * w.re - (w.re + 1) * Real.log ‖w + 1‖ - (z.im - Real.pi) * w.im) := by
  have harg : Complex.arg (w + 1) ≤ Real.pi :=
    (le_abs_self _).trans (Complex.abs_arg_le_pi _)
  have hmul := mul_le_mul_of_nonneg_left harg hy
  rw [kernel, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.one_re,
    Complex.add_im, Complex.one_im, add_zero, Complex.log_re, Complex.log_im]
  linarith

theorem kernel_log_re_bound (w : ℂ) : w.re + 1 ≤ ‖w + 1‖ := by
  simpa using Complex.re_le_norm (w + 1)

theorem kernel_log_im_bound (w : ℂ) : w.im ≤ ‖w + 1‖ := by
  simpa using Complex.im_le_norm (w + 1)

theorem kernel_axis_bound {z : ℂ} {x : ℝ} (hx : 0 ≤ x) :
    ‖kernel z ((x : ℂ) * Complex.I)‖ ≤ Real.exp (-(z.im - Real.pi) * x) := by
  have hbase : 1 ≤ ‖(x : ℂ) * Complex.I + 1‖ := by
    simpa [Complex.mul_re] using kernel_log_re_bound ((x : ℂ) * Complex.I)
  have hk := kernel_bound z ((x : ℂ) * Complex.I) (by simpa [Complex.mul_im])
  refine hk.trans ?_
  apply Real.exp_le_exp.mpr
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, mul_one, add_zero]
  linarith [Real.log_nonneg hbase]

theorem vertical_integrable {z : ℂ} (hz : Real.pi < z.im) :
    IntegrableOn (fun x : ℝ => kernel z ((x : ℂ) * Complex.I)) (Ioi 0) := by
  have hc : ContinuousOn (fun x : ℝ => kernel z ((x : ℂ) * Complex.I)) (Ioi 0) := by
    intro x _
    have h : Continuous (fun t : ℝ => (t : ℂ) * Complex.I) :=
      Complex.continuous_ofReal.mul continuous_const
    refine (ContinuousAt.comp' (f := fun t : ℝ => (t : ℂ) * Complex.I) (g := kernel z)
      ?_ h.continuousAt).continuousWithinAt
    exact (kernel_diff z _ (by simp [Complex.mul_re])).continuousAt
  apply (integrableOn_exp_mul_Ioi (a := -(z.im - Real.pi)) (by linarith) 0).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact kernel_axis_bound hx.le


noncomputable def point (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I

theorem point_re (x y : ℝ) : (point x y).re = x := by simp [point, Complex.mul_re]

theorem point_im (x y : ℝ) : (point x y).im = y := by simp [point, Complex.mul_im]

theorem log_term_bound {z w : ℂ} (hw : 0 ≤ w.re)
    (h : max 0 z.re + 1 ≤ Real.log ‖w + 1‖) :
    z.re * w.re - (w.re + 1) * Real.log ‖w + 1‖ ≤ -w.re := by
  have h1 := mul_le_mul_of_nonneg_right (le_max_right 0 z.re) hw
  have h2 := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ w.re + 1)
  have h3 := le_max_left 0 z.re
  linarith

noncomputable def threshold (z : ℂ) : ℝ := Real.exp (max 0 z.re + 1)

theorem above_threshold_log {z w : ℂ} {R : ℝ} (hR : threshold z ≤ R) (hw : R ≤ ‖w + 1‖) :
    max 0 z.re + 1 ≤ Real.log ‖w + 1‖ := by
  rw [← Real.log_exp (max 0 z.re + 1)]
  exact Real.log_le_log (Real.exp_pos _) (hR.trans hw)

theorem top_bound (z : ℂ) {R x : ℝ} (hR : threshold z ≤ R) (hx : 0 ≤ x) :
    ‖kernel z (point x R)‖ ≤ Real.exp (-(z.im - Real.pi) * R) := by
  have hp : 0 ≤ R := (Real.exp_pos (max 0 z.re + 1)).le.trans hR
  have hx' : 0 ≤ (point x R).re := by simpa only [point_re] using hx
  have hR' : R ≤ ‖point x R + 1‖ := by
    simpa only [point_im] using kernel_log_im_bound (point x R)
  have hk := kernel_bound z (point x R) (by simpa only [point_im] using hp)
  have ht := log_term_bound (z := z) hx' (above_threshold_log hR hR')
  refine hk.trans (Real.exp_le_exp.mpr ?_)
  rw [point_re, point_im]
  rw [point_re] at ht
  linarith

theorem right_bound {z : ℂ} (hz : Real.pi < z.im) {R y : ℝ} (hR : threshold z ≤ R) (hy : 0 ≤ y) :
    ‖kernel z (point R y)‖ ≤ Real.exp (-R) := by
  have hp : 0 ≤ R := (Real.exp_pos (max 0 z.re + 1)).le.trans hR
  have hx' : 0 ≤ (point R y).re := by simpa only [point_re] using hp
  have hR' : R ≤ ‖point R y + 1‖ := by
    refine le_trans (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by positivity)) ?_
    simpa only [point_re] using kernel_log_re_bound (point R y)
  have hk := kernel_bound z (point R y) (by simpa only [point_im] using hy)
  have ht := log_term_bound (z := z) hx' (above_threshold_log hR hR')
  refine hk.trans (Real.exp_le_exp.mpr ?_)
  rw [point_re, point_im]
  rw [point_re] at ht
  linarith [mul_nonneg (sub_nonneg.mpr hz.le) hy]

noncomputable def topEdge (z : ℂ) (R : ℝ) : ℂ := ∫ x in (0 : ℝ)..R, kernel z (point x R)

noncomputable def rightEdge (z : ℂ) (R : ℝ) : ℂ := ∫ x in (0 : ℝ)..R, kernel z (point R x)

theorem exp_edge_limit (a : ℝ) (ha : 0 < a) :
    Tendsto (fun R : ℝ => Real.exp (-a * R) * R) atTop (𝓝 0) := by
  simpa only [Real.rpow_one, mul_comm] using
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha

theorem top_limit {z : ℂ} (hz : Real.pi < z.im) :
    Tendsto (topEdge z) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (exp_edge_limit (z.im - Real.pi) (sub_pos.mpr hz)) (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [eventually_ge_atTop (threshold z)] with R hR
  have hp : 0 ≤ R := (Real.exp_pos (max 0 z.re + 1)).le.trans hR
  unfold topEdge
  simpa only [sub_zero, abs_of_nonneg hp] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := R) (f := fun x => kernel z (point x R)) (C := Real.exp (-(z.im - Real.pi) * R))
      (fun x hx => top_bound z hR (by
        have h := uIoc_subset_uIcc hx
        rw [uIcc_of_le hp] at h
        exact h.1)))

theorem right_limit {z : ℂ} (hz : Real.pi < z.im) :
    Tendsto (rightEdge z) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (exp_edge_limit 1 zero_lt_one) (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [eventually_ge_atTop (threshold z)] with R hR
  have hp : 0 ≤ R := (Real.exp_pos (max 0 z.re + 1)).le.trans hR
  unfold rightEdge
  simpa only [sub_zero, abs_of_nonneg hp, neg_mul, one_mul] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := R) (f := fun x => kernel z (point R x)) (C := Real.exp (-R))
      (fun x hx => right_bound hz hR (by
        have h := uIoc_subset_uIcc hx
        rw [uIcc_of_le hp] at h
        exact h.1)))

theorem contour_identity (z : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in (0 : ℝ)..R, integrand z x) - topEdge z R +
      Complex.I * rightEdge z R - Complex.I * (∫ y in (0 : ℝ)..R, kernel z ((y : ℂ) * Complex.I)) = 0 := by
  have hDiff : DifferentiableOn ℂ (kernel z)
      ([[((0 : ℂ).re), (point R R).re]] ×ℂ [[((0 : ℂ).im), (point R R).im]]) := by
    intro w hw
    rw [Complex.mem_reProdIm, Complex.zero_re, point_re, uIcc_of_le hR] at hw
    exact (kernel_diff z w hw.1.1).differentiableWithinAt
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (kernel z) 0 (point R R) hDiff
  have hb : (∫ x in (0 : ℝ)..R, kernel z (x : ℂ)) = ∫ x in (0 : ℝ)..R, integrand z x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hR] at hx
    exact kernel_real z hx.1
  simp only [point_re, point_im, Complex.zero_re, Complex.zero_im, Complex.ofReal_zero, zero_mul,
    add_zero, zero_add, smul_eq_mul, hb] at h
  exact h

theorem ent_contour {z : ℂ} (hz : Real.pi < z.im) :
    ent z = Complex.I * (∫ y in Ioi (0 : ℝ), kernel z ((y : ℂ) * Complex.I)) := by
  have hb : Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, integrand z x) atTop (𝓝 (ent z)) :=
    intervalIntegral_tendsto_integral_Ioi 0 (integrand_integrable z) tendsto_id
  have hl := intervalIntegral_tendsto_integral_Ioi 0 (vertical_integrable hz) tendsto_id
  have hlim := ((hb.sub (top_limit hz)).add ((right_limit hz).const_mul Complex.I)).sub
    (hl.const_mul Complex.I)
  have hzero : Tendsto (fun R : ℝ => (∫ x in (0 : ℝ)..R, integrand z x) - topEdge z R +
      Complex.I * rightEdge z R - Complex.I * (∫ y in (0 : ℝ)..R, kernel z ((y : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (contour_identity z hR).symm
  have heq := tendsto_nhds_unique hlim hzero
  simpa only [sub_zero, mul_zero, add_zero, sub_eq_zero] using heq

theorem norm_ent_upper {z : ℂ} (hz : Real.pi < z.im) : ‖ent z‖ ≤ (z.im - Real.pi)⁻¹ := by
  rw [ent_contour hz, norm_mul, Complex.norm_I, one_mul]
  have hneg : -(z.im - Real.pi) < 0 := by linarith
  have hbound : ∀ᵐ x : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
      ‖kernel z ((x : ℂ) * Complex.I)‖ ≤ Real.exp (-(z.im - Real.pi) * x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact kernel_axis_bound hx.le
  calc
    _ ≤ ∫ x in Ioi (0 : ℝ), ‖kernel z ((x : ℂ) * Complex.I)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-(z.im - Real.pi) * x) :=
      integral_mono_ae (vertical_integrable hz).norm (integrableOn_exp_mul_Ioi hneg _) hbound
    _ = _ := by rw [integral_exp_mul_Ioi hneg, mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

theorem norm_ent_large_im {z : ℂ} (hz : Real.pi < |z.im|) : ‖ent z‖ ≤ (|z.im| - Real.pi)⁻¹ := by
  by_cases hs : 0 ≤ z.im
  · rw [abs_of_nonneg hs] at hz ⊢
    exact norm_ent_upper hz
  · rw [abs_of_neg (lt_of_not_ge hs)] at hz ⊢
    have hneg : Real.pi < (starRingEnd ℂ z).im := by simpa only [Complex.conj_im] using hz
    simpa only [ent_conj, Complex.norm_conj, Complex.conj_im] using norm_ent_upper hneg

theorem small_inverse {ε q : ℝ} (hε : 0 < ε) (h : ε⁻¹ < q) : q⁻¹ < ε := by
  have hq := (inv_pos.mpr hε).trans h
  rw [← one_div]
  apply (div_lt_iff₀ hq).mpr
  calc
    1 = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
    _ < ε * q := mul_lt_mul_of_pos_left h hε

theorem uniform_parabolic (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → z.re ≤ z.im ^ 2 → ‖ent z‖ < ε := by
  let T := Real.pi + 1 + ε⁻¹
  have hT : 0 < T := by positivity
  refine ⟨T ^ 2 + 2 * T + 1, by positivity, fun z hnorm hpar => ?_⟩
  by_cases hi : T < |z.im|
  · have hgap : ε⁻¹ < |z.im| - Real.pi := by linarith
    have hz : Real.pi < |z.im| := by linarith [inv_pos.mpr hε]
    exact (norm_ent_large_im hz).trans_lt (small_inverse hε hgap)
  by_cases hr : z.re < -T
  · have hgap : ε⁻¹ < -z.re := by linarith [Real.pi_pos]
    exact (norm_ent_left (hr.trans (by linarith))).trans_lt (small_inverse hε hgap)
  · have hi' : |z.im| ≤ T := le_of_not_gt hi
    have hsq : z.im ^ 2 ≤ T ^ 2 := sq_le_sq.mpr (by simpa only [abs_of_pos hT] using hi')
    have hre : |z.re| ≤ T ^ 2 + T := abs_le.mpr
      ⟨by linarith [le_of_not_gt hr, sq_nonneg T], by linarith⟩
    linarith [Complex.norm_le_abs_re_add_abs_im z]

theorem ray_limit (w : ℂ) (hw : w ≠ 0) (hdir : ¬ (w.im = 0 ∧ 0 < w.re)) :
    Tendsto (fun r : ℝ => ‖ent ((r : ℂ) * w)‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, _, hR⟩ := uniform_parabolic ε hε
  have hnorm : ∀ᶠ r : ℝ in atTop, R ≤ ‖(r : ℂ) * w‖ := by
    filter_upwards [eventually_ge_atTop (max 0 (R / ‖w‖))] with r hr
    have hr0 : 0 ≤ r := (le_max_left _ _).trans hr
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact (div_le_iff₀ (norm_pos_iff.mpr hw)).mp ((le_max_right _ _).trans hr)
  have hpar : ∀ᶠ r : ℝ in atTop, ((r : ℂ) * w).re ≤ ((r : ℂ) * w).im ^ 2 := by
    by_cases hi : w.im = 0
    · have hp : w.re ≤ 0 := le_of_not_gt (fun h => hdir ⟨hi, h⟩)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      simpa [Complex.mul_re, Complex.mul_im, hi] using mul_nonpos_of_nonneg_of_nonpos hr hp
    · have hs : 0 < w.im ^ 2 := sq_pos_of_ne_zero hi
      filter_upwards [eventually_ge_atTop (max 0 (w.re / w.im ^ 2))] with r hr
      have hr0 : 0 ≤ r := (le_max_left _ _).trans hr
      have hmul : w.re ≤ r * w.im ^ 2 := (div_le_iff₀ hs).mp ((le_max_right _ _).trans hr)
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]
      exact (mul_le_mul_of_nonneg_left hmul hr0).trans_eq (by ring)
  filter_upwards [hnorm, hpar] with r hrnorm hrpar
  simpa only [Real.dist_eq, sub_zero, abs_norm] using hR ((r : ℂ) * w) hrnorm hrpar

theorem integrand_real_re (r u : ℝ) :
    (integrand (r : ℂ) u).re = Real.exp (r * u - weight u) := by
  rw [integrand, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_exp]
  rfl

theorem positive_lower {r : ℝ} (hr : 0 ≤ r) :
    Real.exp (r - 3 * Real.log 3) ≤ ‖ent (r : ℂ)‖ := by
  have hi := integrand_integrable (r : ℂ)
  have hreal : IntegrableOn (fun x => (integrand (r : ℂ) x).re) (Ioi (0 : ℝ)) := hi.re
  have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi 0 := fun _ hx => zero_lt_one.trans hx.1
  calc
    _ = ∫ _ in Ioc (1 : ℝ) 2, Real.exp (r - 3 * Real.log 3) := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num)]
      norm_num
    _ ≤ ∫ x in Ioc (1 : ℝ) 2, (integrand (r : ℂ) x).re := by
      refine setIntegral_mono_on (integrableOn_const (by simp))
        (hreal.mono_set hsub) measurableSet_Ioc fun x hx => ?_
      rw [integrand_real_re]
      apply Real.exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_left hx.1.le hr
      have hx1 : 1 ≤ x + 1 := by linarith [hx.1]
      have hlog := Real.log_le_log (by linarith : 0 < x + 1) (by linarith [hx.2] : x + 1 ≤ 3)
      have hwei : weight x ≤ 3 * Real.log 3 :=
        mul_le_mul (by linarith [hx.2]) hlog (Real.log_nonneg hx1) (by positivity)
      linarith
    _ ≤ ∫ x in Ioi (0 : ℝ), (integrand (r : ℂ) x).re :=
      setIntegral_mono_set hreal (Eventually.of_forall fun x => by
        change 0 ≤ (integrand (r : ℂ) x).re
        rw [integrand_real_re]
        positivity)
        (Eventually.of_forall hsub)
    _ = (ent (r : ℂ)).re := integral_re hi
    _ ≤ _ := Complex.re_le_norm _

theorem positive_growth : Tendsto (fun r : ℝ => ‖ent (r : ℂ)‖) atTop atTop := by
  refine tendsto_atTop_mono' _ ((eventually_ge_atTop (0 : ℝ)).mono fun _ hr => positive_lower hr) ?_
  refine Real.tendsto_exp_atTop.comp ?_
  exact tendsto_atTop_add_const_right _ _ tendsto_id

end OMA.X_mo_368693

open OMA.X_mo_368693

theorem OMA.solution : type_of% @OMA.S_mo_368693.main := by
  refine ⟨ent, ent_entire, positive_growth, ray_limit, 1, zero_lt_one, ?_⟩
  simpa only [one_mul] using uniform_parabolic
