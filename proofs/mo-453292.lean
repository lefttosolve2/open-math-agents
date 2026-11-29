import OMAStatements.S_mo_453292

open MeasureTheory ProbabilityTheory

namespace GaussianZeroMoments

noncomputable def weight (n : ℕ) (x : ℝ) := x ^ n * Real.exp (-(3 / 2 : ℝ) * x ^ 2)

theorem weight_integrable (n : ℕ) : Integrable (weight n) := by
  unfold weight
  simpa only [Real.rpow_natCast] using
    integrable_rpow_mul_exp_neg_mul_sq (b := (3 / 2 : ℝ)) (s := (n : ℝ)) (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) n; linarith)

theorem weight_deriv (n : ℕ) (x : ℝ) : HasDerivAt (weight (n + 1))
    ((n + 1 : ℝ) * weight n x - 3 * weight (n + 2) x) x := by
  have e : HasDerivAt (fun y : ℝ => Real.exp (-(3/2:ℝ) * y ^ 2))
      (Real.exp (-(3/2:ℝ) * x ^ 2) * (-(3/2:ℝ) * (2*x))) x := by
    convert (((hasDerivAt_id x).pow 2).const_mul (-(3/2:ℝ))).exp using 1 <;> simp
  convert (((hasDerivAt_id x).pow (n+1)).mul e) using 1 <;>
    first | rfl | (simp [weight, pow_succ]; ring) | ring

theorem recurrence (n : ℕ) :
    (n + 1 : ℝ) * (∫ x : ℝ, weight n x) = 3 * ∫ x : ℝ, weight (n+2) x := by
  have h := integral_eq_zero_of_hasDerivAt_of_integrable (weight_deriv n)
    (((weight_integrable n).const_mul (n+1:ℝ)).sub ((weight_integrable (n+2)).const_mul 3))
    (weight_integrable (n+1))
  rw [integral_sub ((weight_integrable n).const_mul _) ((weight_integrable (n+2)).const_mul _),
    integral_const_mul, integral_const_mul, sub_eq_zero] at h
  exact h

noncomputable def perturb (x : ℝ) := (1 + x ^ 2 + 3 * x ^ 4) * Real.exp (- x ^ 2)

noncomputable def perturbSecond (x : ℝ) := (30 * x ^ 2 - 50 * x ^ 4 + 12 * x ^ 6) * Real.exp (- x ^ 2)

private theorem exp_neg_sq_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2)) (Real.exp (-x ^ 2) * -(2*x)) x := by
  convert (((hasDerivAt_id x).pow 2).neg).exp using 1 <;> simp

private theorem perturb_deriv_at (x : ℝ) : HasDerivAt perturb
    ((10 * x ^ 3 - 6 * x ^ 5) * Real.exp (-x ^ 2)) x := by
  have h := (((hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_id x).pow 2)).add
      (((hasDerivAt_id x).pow 4).const_mul 3)).mul (exp_neg_sq_deriv x)
  convert h using 1 <;> first | rfl | (simp [perturb]; ring) | ring

theorem deriv_deriv_perturb : deriv (deriv perturb) = perturbSecond := by
  rw [show deriv perturb = fun x : ℝ => (10 * x ^ 3 - 6 * x ^ 5) * Real.exp (-x ^ 2) from
    funext fun x => (perturb_deriv_at x).deriv]
  funext x
  apply HasDerivAt.deriv
  have h := ((((hasDerivAt_id x).pow 3).const_mul 10).sub
      (((hasDerivAt_id x).pow 5).const_mul 6)).mul (exp_neg_sq_deriv x)
  convert h using 1 <;> first | rfl | (simp [perturbSecond]; ring) | ring

private theorem combined (x : ℝ) :
    gaussianPDFReal 0 1 (-x) * Real.exp (- x ^ 2) =
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(3/2:ℝ) * x ^ 2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, neg_sq, mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem perturbSecond_average_zero :
    (∫ y : ℝ, gaussianPDFReal 0 1 (-y) * perturbSecond y) = 0 := by
  have hf (y : ℝ) : gaussianPDFReal 0 1 (-y) * perturbSecond y =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (30 * weight 2 y - 50 * weight 4 y + 12 * weight 6 y) := by
    unfold perturbSecond
    rw [mul_left_comm, combined]
    simp [weight]
    ring
  simp_rw [hf]
  have hsub : Integrable (fun y : ℝ => 30 * weight 2 y - 50 * weight 4 y) :=
    ((weight_integrable 2).const_mul 30).sub ((weight_integrable 4).const_mul 50)
  rw [integral_const_mul, integral_add hsub ((weight_integrable 6).const_mul 12),
    integral_sub ((weight_integrable 2).const_mul 30) ((weight_integrable 4).const_mul 50),
    integral_const_mul, integral_const_mul, integral_const_mul]
  have h₂ := recurrence 2
  have h₄ := recurrence 4
  norm_num at h₂ h₄
  apply mul_eq_zero_of_right
  linarith

theorem perturb_average_gt_value :
    perturb 0 < ∫ y : ℝ, gaussianPDFReal 0 1 (-y) * perturb y := by
  have hf (y : ℝ) : gaussianPDFReal 0 1 (-y) * perturb y =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (weight 0 y + weight 2 y + 3 * weight 4 y) := by
    unfold perturb
    rw [mul_left_comm, combined]
    simp [weight]
    ring
  simp_rw [hf]
  have hadd : Integrable (fun y : ℝ => weight 0 y + weight 2 y) :=
    (weight_integrable 0).add (weight_integrable 2)
  rw [integral_const_mul, integral_add hadd
    ((weight_integrable 4).const_mul 3), integral_add (weight_integrable 0) (weight_integrable 2),
    integral_const_mul]
  have h₀ := recurrence 0
  have h₂ := recurrence 2
  norm_num at h₀ h₂
  have hsum : (∫ x : ℝ, weight 0 x) + (∫ x : ℝ, weight 2 x) + 3 * (∫ x : ℝ, weight 4 x) =
      (7/3:ℝ) * ∫ x : ℝ, weight 0 x := by linarith
  rw [hsum, show (∫ x : ℝ, weight 0 x) = Real.sqrt (Real.pi / (3/2)) by simpa [weight] using integral_gaussian (3/2)]
  simp only [perturb, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0),
    neg_zero, Real.exp_zero, mul_zero, add_zero, mul_one]
  have ha := Real.sq_sqrt (show 0 ≤ 2 * Real.pi by positivity)
  have hb := Real.sq_sqrt (show 0 ≤ Real.pi / (3 / 2) by positivity)
  have hp := Real.pi_pos
  rw [← div_eq_inv_mul, lt_div_iff₀ (by positivity), one_mul]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow, ha, hb]
  linarith


end GaussianZeroMoments

namespace GaussianWitness

/-- Odd primitive of the unnormalized standard Gaussian density. -/
noncomputable def base (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2) / 2)

/-- A small even perturbation of the primitive. -/
noncomputable def witness (ε x : ℝ) : ℝ := base x + ε * GaussianZeroMoments.perturb x

end GaussianWitness

open MeasureTheory ProbabilityTheory
open OMA.S_mo_453292

namespace GaussianConvolutionRoots

private theorem tiltedKernel (x t : ℝ) :
    Real.exp (x^2/2) * kernel 1 x t = kernel 1 0 t * Real.exp (x*t) := by
  simp only [kernel, one_pow, Real.toNNReal_one, gaussianPDFReal, NNReal.coe_one,
    sub_zero, mul_one, zero_sub, neg_sq]
  rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2 <;> ring

/-- Multiplying a standard Gaussian convolution by exp(x²/2) makes it a strictly
antitone function when its continuous input is positive to the left of zero and
negative to the right. This proves uniqueness of every Gaussian-smoothed zero. -/
theorem strictAnti_tilted {g : ℝ → ℝ} (hc : Continuous g) (hi : convolvable 1 g)
    (hl : ∀ t < 0, 0 < g t) (hr : ∀ t > 0, g t < 0) :
    StrictAnti (fun x : ℝ => Real.exp (x^2/2) * smooth 1 g x) := by
  let T (x t : ℝ) := Real.exp (x^2/2) * (kernel 1 x t * g t)
  have T_eq (x t : ℝ) : T x t = (kernel 1 0 t * Real.exp (x*t)) * g t := by
    dsimp [T]; rw [← mul_assoc, tiltedKernel]
  have T_pos (t : ℝ) : 0 < kernel 1 0 t := by
    simpa [kernel] using gaussianPDFReal_pos 0 1 (0-t) (by norm_num)
  intro a b hab
  have diff_pos {t : ℝ} (ht : t ≠ 0) : T b t < T a t := by
    rw [T_eq, T_eq]
    rcases lt_or_gt_of_ne ht with h | h
    · apply mul_lt_mul_of_pos_right _ (hl t h)
      apply mul_lt_mul_of_pos_left _ (T_pos t)
      exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_right hab h)
    · apply mul_lt_mul_of_neg_right _ (hr t h)
      apply mul_lt_mul_of_pos_left _ (T_pos t)
      exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hab h)
  have tcont (x : ℝ) : Continuous (T x) := by
    simp only [T, kernel, gaussianPDFReal]; fun_prop
  have ti (x : ℝ) : Integrable (T x) := (hi x).const_mul _
  have pos : 0 < ∫ t : ℝ, T a t - T b t := by
    apply integral_pos_of_integrable_nonneg_nonzero ((tcont a).sub (tcont b)) ((ti a).sub (ti b))
    · intro t
      by_cases ht : t = 0
      · subst t; simp [T_eq]
      · exact sub_nonneg.mpr (diff_pos ht).le
    · exact ne_of_gt (sub_pos.mpr (diff_pos (show (1 : ℝ) ≠ 0 by norm_num)))
  rw [integral_sub (ti a) (ti b)] at pos
  simpa only [T, integral_const_mul, smooth] using sub_pos.mp pos

/-- If the smoothed curvature vanishes at the origin, that zero is unique. -/
theorem soleZero_smoothed {g : ℝ → ℝ} (hc : Continuous g) (hi : convolvable 1 g)
    (hl : ∀ t < 0, 0 < g t) (hr : ∀ t > 0, g t < 0)
    (hz : smooth 1 g 0 = 0) : soleZero (smooth 1 g) 0 := by
  intro x
  constructor
  · intro h
    apply (strictAnti_tilted hc hi hl hr).injective
    simp [h,hz]
  · rintro rfl; exact hz

end GaussianConvolutionRoots

open MeasureTheory ProbabilityTheory Set
open OMA.S_mo_453292

namespace GaussianWitness

private noncomputable abbrev normal := gaussianReal 0 1

private theorem cdf_density (x : ℝ) :
    cdf normal x = ∫ t in Iic x, gaussianPDFReal 0 1 t := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 (by norm_num),
    ENNReal.toReal_ofReal (integral_nonneg fun t => gaussianPDFReal_nonneg _ _ _)]

private theorem base_cdf (x : ℝ) : base x = Real.sqrt (2 * Real.pi) *
    (cdf normal x - cdf normal 0) := by
  rw [cdf_density, cdf_density, intervalIntegral.integral_Iic_sub_Iic
    (integrable_gaussianPDFReal 0 1).integrableOn (integrable_gaussianPDFReal 0 1).integrableOn]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  have hc : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, ← mul_assoc,
    mul_inv_cancel₀ hc, one_mul]

private theorem cdf_sum (x : ℝ) :
    (∫ t, cdf normal (x-t) ∂normal) = cdf (gaussianReal 0 2) x := by
  let f : ℝ → ℝ := (Iic x).indicator 1
  have inner (t : ℝ) : (∫ z, f (t+z) ∂normal) = cdf normal (x-t) := by
    rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    by_cases h : t + z ≤ x
    · simp [f, h, show z ≤ x-t by linarith]
    · simp [f, h, show ¬ z ≤ x-t by linarith]
  have hi : Integrable f (normal ∗ normal) := (integrable_const (1:ℝ)).indicator measurableSet_Iic
  have h := integral_conv hi
  simp_rw [inner] at h
  rw [gaussianReal_conv_gaussianReal] at h
  rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic]
  have two : (1 : NNReal) + 1 = 2 := by norm_num
  simpa [f, two] using h.symm

private theorem cdf_doubled (x : ℝ) :
    cdf (gaussianReal 0 2) x = cdf normal (x / Real.sqrt 2) := by
  let r := Real.sqrt 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hmap : normal.map (r * ·) = gaussianReal 0 2 := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; ext; simp [r]
  rw [cdf_eq_real, cdf_eq_real, ← hmap, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  congr 1; ext t
  change r*t ≤ x ↔ t ≤ x/r
  rw [le_div_iff₀ hr, mul_comm]

theorem kernel_one_eq_gaussianPDFReal (x t : ℝ) : kernel 1 x t = gaussianPDFReal x 1 t := by
  simp [kernel, gaussianPDFReal, show (x-t)^2=(t-x)^2 by ring]

theorem abs_base_le (x : ℝ) : |base x| ≤ Real.sqrt (2 * Real.pi) := by
  rw [base_cdf, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  suffices h : |cdf normal x - cdf normal 0| ≤ 1 by
    simpa using mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (2 * Real.pi))
  exact abs_le.mpr ⟨by linarith [cdf_nonneg normal x, cdf_le_one normal 0],
    by linarith [cdf_le_one normal x, cdf_nonneg normal 0]⟩

theorem convolvable_base : convolvable 1 base := by
  intro x
  simp only [kernel_one_eq_gaussianPDFReal]
  have m : Measurable base := by
    simp_rw [funext base_cdf]
    exact measurable_const.mul ((monotone_cdf normal).measurable.sub measurable_const)
  apply ((integrable_gaussianPDFReal x 1).mul_const (Real.sqrt (2 * Real.pi))).mono'
    ((measurable_gaussianPDFReal x 1).mul m).aestronglyMeasurable
  apply ae_of_all
  intro t
  rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_left (abs_base_le _) (gaussianPDFReal_nonneg _ _ _)

/-- Convolving the odd Gaussian primitive with the standard Gaussian dilates its argument. -/
theorem smooth_base (x : ℝ) : smooth 1 base x = base (x / Real.sqrt 2) := by
  have hmap : normal.map (x - ·) = gaussianReal x 1 := by
    simpa using gaussianReal_map_const_sub (μ:=0) (v:=1) x
  have mCDF : Measurable (cdf normal) := (monotone_cdf normal).measurable
  have mb : Measurable base := by
    simp_rw [funext base_cdf]; exact measurable_const.mul (mCDF.sub measurable_const)
  have hi : Integrable (fun t => cdf normal (x-t)) normal := by
    refine Integrable.of_bound ((mCDF.comp (by fun_prop)).aestronglyMeasurable) 1 (ae_of_all _ fun t => ?_)
    simpa [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)] using cdf_le_one normal (x-t)
  unfold smooth
  simp_rw [kernel_one_eq_gaussianPDFReal, ← smul_eq_mul]
  rw [← integral_gaussianReal_eq_integral_smul (by norm_num), ← hmap,
    integral_map (by fun_prop) mb.aestronglyMeasurable]
  simp_rw [base_cdf]
  rw [integral_const_mul, integral_sub hi (integrable_const _), integral_const, cdf_sum,
    cdf_doubled]
  simp

/-- A centered Gaussian convolution preserves a zero at the origin for every odd input. -/
theorem smooth_at_zero_of_odd {g : ℝ → ℝ} (hg : Function.Odd g) : smooth 1 g 0 = 0 := by
  unfold smooth
  have hp (t : ℝ) : kernel 1 0 (-t) = kernel 1 0 t := by simp [kernel, gaussianPDFReal]
  have h := integral_neg_eq_self (μ := (volume : Measure ℝ)) (fun t : ℝ => kernel 1 0 t * g t)
  have hneg (x : ℝ) : g (-x) = -g x := hg x
  simp only [hp, hneg, mul_neg, integral_neg] at h
  linarith


end GaussianWitness

open MeasureTheory ProbabilityTheory GaussianZeroMoments
open OMA.S_mo_453292
open scoped ContDiff

namespace GaussianWitness

/-- Uniform bounds on all monomials through order six times the standard Gaussian. -/
theorem gauss_monomial_bound (x : ℝ) {k : ℕ} (hk : k ≤ 6) :
    |x ^ k * Real.exp (-(x^2)/2)| ≤ 48 := by
  rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), neg_div, Real.exp_neg,
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have hnonneg : 0 ≤ x^2 / 2 := by positivity
  have he : 1 ≤ Real.exp (x^2/2) := Real.one_le_exp hnonneg
  by_cases h : |x| ≤ 1
  · have hpow := pow_le_one₀ (abs_nonneg x) h (n := k)
    linarith
  · have hpow := pow_le_pow_right₀ (le_of_not_ge h) hk
    have hex := Real.pow_div_factorial_le_exp (x^2/2) hnonneg 3
    norm_num at hex
    rw [show |x| ^ 6 = x ^ 6 by rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ x ^ 6)]] at hpow
    nlinarith

theorem base_deriv_at (x : ℝ) : HasDerivAt base (Real.exp (-(x^2)/2)) x := by
  let H : ℝ → ℝ := fun t => Real.exp (-(t^2)/2)
  have hc : Continuous H := by unfold H; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem base_deriv : deriv base = fun x : ℝ => Real.exp (-(x ^ 2)/2) :=
  funext fun x => (base_deriv_at x).deriv

theorem base_smooth : ContDiff ℝ ∞ base := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (base_deriv_at x).differentiableAt, ?_⟩
  rw [base_deriv]
  fun_prop

theorem base_second_at (x : ℝ) :
    HasDerivAt (deriv base) (-x * Real.exp (-(x^2)/2)) x := by
  rw [base_deriv]
  convert ((((hasDerivAt_id x).pow 2).neg.div_const 2).exp) using 1 <;>
    first | rfl | (simp; ring)

theorem base_second : deriv (deriv base) = fun x => -x * Real.exp (-(x^2)/2) :=
  funext fun x => (base_second_at x).deriv

theorem perturb_smooth : ContDiff ℝ ∞ perturb := by unfold perturb; fun_prop

theorem perturb_first (x : ℝ) : deriv perturb x = (10*x^3-6*x^5)*Real.exp (-(x^2)) := by
  have h := (((hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_id x).pow 2)).add
      (((hasDerivAt_id x).pow 4).const_mul 3)).mul (((hasDerivAt_id x).pow 2).neg.exp)
  convert h.deriv using 1 <;> first | rfl | (simp; ring)

theorem witness_smooth (ε : ℝ) : ContDiff ℝ ∞ (witness ε) := by
  exact base_smooth.add (contDiff_const.mul perturb_smooth)

theorem witness_first (ε : ℝ) : deriv (witness ε) = fun x => deriv base x + ε * deriv perturb x := by
  funext x
  exact (((base_deriv_at x).differentiableAt.hasDerivAt).add
    (((perturb_smooth.differentiable (by simp) x).hasDerivAt).const_mul ε)).deriv

theorem witness_second (ε : ℝ) : deriv (deriv (witness ε)) =
    fun x => -x * Real.exp (-(x^2)/2) + ε * perturbSecond x := by
  rw [witness_first]
  funext x
  have hd : DifferentiableAt ℝ (deriv perturb) x :=
    ((contDiff_infty_iff_deriv.mp perturb_smooth).2.differentiable (by simp)) x
  simpa only [deriv_deriv_perturb, Pi.add_def] using ((base_second_at x).add (hd.hasDerivAt.const_mul ε)).deriv

private theorem exp_product (x : ℝ) :
    Real.exp (-(x^2)) = Real.exp (-(x^2)/2) * Real.exp (-(x^2)/2) := by
  rw [← Real.exp_add]; congr 1; ring

theorem witness_first_positive {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε ≤ 1/10000) (x : ℝ) :
    0 < deriv (witness ε) x := by
  let E := Real.exp (-(x ^ 2) / 2)
  have h3 := (abs_le.mp (gauss_monomial_bound x (k := 3) (by decide)))
  have h5 := (abs_le.mp (gauss_monomial_bound x (k := 5) (by decide)))
  have hP : -768 ≤ (10*x^3-6*x^5)*E := by dsimp [E]; linarith [h3.1,h5.2]
  have he : 0 < 1 + ε*((10*x^3-6*x^5)*E) := by
    nlinarith [mul_nonneg hε (show 0 ≤ (10*x^3-6*x^5)*E + 768 by linarith)]
  simp only [witness_first, base_deriv, perturb_first, exp_product]
  change 0 < E + ε * ((10*x^3-6*x^5)*(E*E))
  have hs : E + ε * ((10*x^3-6*x^5)*(E*E)) = E * (1 + ε*((10*x^3-6*x^5)*E)) := by ring
  rw [hs]; exact mul_pos (Real.exp_pos _) he

private theorem curvature_factor {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε ≤ 1/10000) (x : ℝ) :
    0 < 1 - ε*((30*x - 50*x^3 + 12*x^5)*Real.exp (-(x^2)/2)) := by
  let E := Real.exp (-(x^2)/2)
  have h1 := (abs_le.mp (gauss_monomial_bound x (k := 1) (by decide))).2
  have h3 := (abs_le.mp (gauss_monomial_bound x (k := 3) (by decide))).1
  have h5 := (abs_le.mp (gauss_monomial_bound x (k := 5) (by decide))).2
  simp only [pow_one] at h1
  have hP : (30*x - 50*x^3 + 12*x^5)*E ≤ 4416 := by dsimp [E]; linarith
  change 0 < 1 - ε * ((30*x-50*x^3+12*x^5)*E)
  nlinarith [mul_nonneg hε (sub_nonneg.mpr hP)]

private theorem witness_second_factor (ε x : ℝ) :
    deriv (deriv (witness ε)) x = -x * Real.exp (-(x^2)/2) *
      (1 - ε*((30*x-50*x^3+12*x^5)*Real.exp (-(x^2)/2))) := by
  simp only [witness_second, perturbSecond, exp_product]; ring

theorem witness_second_left {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε ≤ 1/10000)
    (x : ℝ) (hx : x<0) : 0 < deriv (deriv (witness ε)) x := by
  rw [witness_second_factor]
  exact mul_pos (mul_pos (neg_pos.mpr hx) (Real.exp_pos _)) (curvature_factor hε hsmall x)

theorem witness_second_right {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε ≤ 1/10000)
    (x : ℝ) (hx : 0<x) : deriv (deriv (witness ε)) x < 0 := by
  rw [witness_second_factor]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hx) (Real.exp_pos _))
    (curvature_factor hε hsmall x)

theorem witness_shape {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε ≤ 1/10000) :
    ContDiff ℝ ∞ (witness ε) ∧ Monotone (witness ε) ∧
    StrictConvexOn ℝ (Set.Iio 0) (witness ε) ∧ StrictConcaveOn ℝ (Set.Ioi 0) (witness ε) ∧
    soleZero (deriv (deriv (witness ε))) 0 := by
  refine ⟨witness_smooth ε, (strictMono_of_deriv_pos (witness_first_positive hε hsmall)).monotone,
    strictConvexOn_of_deriv2_pos' (convex_Iio 0) (witness_smooth ε).continuous.continuousOn
      (witness_second_left hε hsmall),
    strictConcaveOn_of_deriv2_neg' (convex_Ioi 0) (witness_smooth ε).continuous.continuousOn
      (witness_second_right hε hsmall), ?_⟩
  intro x
  constructor
  · intro hz
    rcases lt_trichotomy x 0 with h | h | h
    · exact ((witness_second_left hε hsmall x h).ne' hz).elim
    · exact h
    · exact ((witness_second_right hε hsmall x h).ne hz).elim
  · rintro rfl; simp [witness_second_factor]

end GaussianWitness

open MeasureTheory ProbabilityTheory GaussianZeroMoments OMA.S_mo_453292
open scoped ContDiff

namespace GaussianZeroShift

noncomputable def A : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / (3/2))

private theorem oddMoment {n : ℕ} (hn : Odd n) : (∫ y : ℝ, weight n y) = 0 := by
  have h := integral_neg_eq_self (weight n) (volume : Measure ℝ)
  have he (x : ℝ) : weight n (-x) = -(weight n x) := by
    simp [weight, hn.neg_pow]
  simp_rw [he, integral_neg] at h
  linarith

private def coeff (m : ℝ) : Fin 5 → ℝ :=
  ![1 + m^2 + 3*m^4, 2*m + 12*m^3, 1+18*m^2, 12*m, 3]

private theorem centered_integrand (x z : ℝ) :
    kernel 1 x (x/3+z) * perturb (x/3+z) =
    ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x^2)/3)) *
      ∑ j : Fin 5, coeff (x/3) j * weight j.val z := by
  have ha : -(x - (x/3+z))^2 / 2 + -(x/3+z)^2 = -(x^2)/3 + -(3/2:ℝ)*z^2 := by ring
  simp [kernel, gaussianPDFReal, perturb, weight, coeff, Fin.sum_univ_succ]
  have he := congrArg Real.exp ha
  rw [Real.exp_add, Real.exp_add] at he
  simp only [neg_mul] at he
  linear_combination ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt 2)⁻¹) * (1+(x/3+z)^2+3*(x/3+z)^4) * he

private theorem zeroth : (∫ y : ℝ, weight 0 y) = Real.sqrt (Real.pi / (3/2)) := by
  simpa [weight] using integral_gaussian (3/2)

theorem smooth_perturb (x : ℝ) :
    smooth 1 perturb x = A * (7/3 + 7*x^2/9 + x^4/27) * Real.exp (-(x^2)/3) := by
  unfold smooth
  rw [← integral_add_left_eq_self (μ := volume) (fun y => kernel 1 x y * perturb y) (x/3)]
  simp_rw [centered_integrand]
  rw [integral_const_mul, integral_finsetSum Finset.univ
    (fun (j : Fin 5) _ => (weight_integrable j.val).const_mul (coeff (x/3) j))]
  simp_rw [integral_const_mul]
  simp only [Fin.sum_univ_succ, coeff, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  have h₀ := recurrence 0
  have h₂ := recurrence 2
  norm_num at h₀ h₂
  have h₁ := oddMoment (show Odd 1 by decide)
  have h₃ := oddMoment (show Odd 3 by decide)
  norm_num at *
  rw [h₁, h₃]
  have hm₂ : (∫ a : ℝ, weight 2 a) = (∫ a : ℝ, weight 0 a)/3 := by linarith
  rw [← h₂, hm₂, A, ← zeroth]
  simp [Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ))]
  ring

theorem smooth_perturb_contDiff : ContDiff ℝ ∞ (smooth 1 perturb) := by
  rw [funext smooth_perturb]
  fun_prop

theorem perturb_contDiff : ContDiff ℝ ∞ perturb := by
  unfold perturb
  fun_prop

theorem error_contDiff : ContDiff ℝ ∞ (fun x => smooth 1 perturb x - perturb x) :=
  smooth_perturb_contDiff.sub perturb_contDiff

theorem error_bound (x : ℝ) :
    |smooth 1 perturb x - perturb x| ≤ (100000*|A|+100000) * Real.exp (-9*x^2/32) := by
  let b : ℝ := x^2/100
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have h₀ := Real.one_le_exp hb
  have h₁ := Real.pow_div_factorial_le_exp b hb 1
  have h₂ := Real.pow_div_factorial_le_exp b hb 2
  norm_num [b, Nat.factorial] at h₁ h₂
  have hp : 7/3 + 7*x^2/9 + x^4/27 ≤ 100000 * Real.exp b := by
    dsimp [b] at *; nlinarith only [h₀, h₁, h₂]
  have hq : 1 + x^2 + 3*x^4 ≤ 100000 * Real.exp b := by
    dsimp [b] at *; nlinarith only [h₀, h₁, h₂]
  have hep : Real.exp b * Real.exp (-(x^2)/3) ≤ Real.exp (-9*x^2/32) := by
    rw [← Real.exp_add, Real.exp_le_exp]; dsimp [b]; nlinarith [sq_nonneg x]
  have heq : Real.exp b * Real.exp (-x^2) ≤ Real.exp (-9*x^2/32) := by
    rw [← Real.exp_add, Real.exp_le_exp]; dsimp [b]; nlinarith [sq_nonneg x]
  calc
    _ ≤ |smooth 1 perturb x| + |perturb x| := abs_sub _ _
    _ ≤ (|A| * (100000 * Real.exp b)) * Real.exp (-(x^2)/3) +
          (100000 * Real.exp b) * Real.exp (-x^2) := by
      rw [smooth_perturb, perturb, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (show 0 ≤ (7/3:ℝ)+7*x^2/9+x^4/27 by positivity),
        abs_of_nonneg (show 0 ≤ (1:ℝ)+x^2+3*x^4 by positivity),
        abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      gcongr
    _ = (100000 * |A|) * (Real.exp b * Real.exp (-(x^2)/3)) +
        100000 * (Real.exp b * Real.exp (-x^2)) := by ring
    _ ≤ (100000 * |A|) * Real.exp (-9*x^2/32) +
        100000 * Real.exp (-9*x^2/32) := by gcongr
    _ = _ := by ring


end GaussianZeroShift

open MeasureTheory Set

namespace GaussianWitness

noncomputable def baseError (x : ℝ) : ℝ := base (x / Real.sqrt 2) - base x

/-- The short subinterval used for a uniform lower bound on the baseline deficit. -/
noncomputable def gap : ℝ := 3/4 - 1/Real.sqrt 2

private theorem inv_sqrt_lt : 1 / Real.sqrt 2 < (3/4 : ℝ) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp : 0 < Real.sqrt 2 := by positivity
  rw [div_lt_iff₀ hp]; nlinarith [sq_nonneg (Real.sqrt 2 - 4/3)]

theorem gap_pos : 0 < gap := sub_pos.mpr inv_sqrt_lt

private theorem expcont : Continuous (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) := by fun_prop

private theorem base_primitive (x : ℝ) : HasDerivAt base (Real.exp (-(x ^ 2) / 2)) x :=
  intervalIntegral.integral_hasDerivAt_right (expcont.intervalIntegrable _ _)
    expcont.aestronglyMeasurable.stronglyMeasurableAtFilter expcont.continuousAt

theorem baseError_hasDerivAt (x : ℝ) : HasDerivAt baseError
    ((1 / Real.sqrt 2) * Real.exp (-((x / Real.sqrt 2)^2)/2) - Real.exp (-(x^2)/2)) x := by
  have h := ((base_primitive (x / Real.sqrt 2)).comp x ((hasDerivAt_id x).div_const (Real.sqrt 2))).sub (base_primitive x)
  change HasDerivAt ((fun z => base (z / Real.sqrt 2)) - base) _ x
  simpa only [Function.comp_def, id_eq, mul_comm] using h

theorem baseError_odd (x : ℝ) : baseError (-x) = -baseError x := by
  have h (y : ℝ) : base (-y) = -base y := by
    have q := intervalIntegral.integral_comp_neg (fun t : ℝ => Real.exp (-(t^2)/2)) (a:=y) (b:=0)
    simp only [neg_sq, neg_zero] at q
    unfold base
    rw [← q, intervalIntegral.integral_symm]
  rw [baseError, neg_div, h, h, baseError]; ring

noncomputable def tailWeight (x : ℝ) := Real.exp (-(9*x^2)/32)

theorem tailWeight_pos (x : ℝ) : 0 < tailWeight x := Real.exp_pos _

theorem tailWeight_neg (x : ℝ) : tailWeight (-x) = tailWeight x := by simp [tailWeight]

theorem baseError_tail {x : ℝ} (hx : 0 ≤ x) : baseError x ≤ -(gap*x) * tailWeight x := by
  let a := x / Real.sqrt 2
  let b := (3/4:ℝ)*x
  let d (t : ℝ) := Real.exp (-(t^2)/2)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hab : a ≤ b := by
    dsimp [a,b]; rw [div_eq_mul_inv, mul_comm x]; exact mul_le_mul_of_nonneg_right (by simpa using inv_sqrt_lt.le) hx
  have hbx : b ≤ x := by dsimp [b]; linarith
  have hmono : (∫ t in a..b, tailWeight x) ≤ ∫ t in a..b, d t := by
    apply intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable _ _) (expcont.intervalIntegrable _ _)
    intro t ht
    apply Real.exp_le_exp.mpr
    have h0t := ha.trans ht.1
    have hs := sq_le_sq' (by linarith [ht.1] : -b ≤ t) ht.2
    dsimp [b] at hs; nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hrest : 0 ≤ ∫ t in b..x, d t := intervalIntegral.integral_nonneg hbx (fun t _ => (Real.exp_pos _).le)
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (expcont.intervalIntegrable (μ := volume) 0 a) (expcont.intervalIntegrable a b)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (expcont.intervalIntegrable (μ := volume) 0 b) (expcont.intervalIntegrable b x)
  change (∫ t in 0..a, d t) - (∫ t in 0..x, d t) ≤ _
  change (∫ t in 0..a, d t) + (∫ t in a..b, d t) = (∫ t in 0..b, d t) at h₁
  change (∫ t in 0..b, d t) + (∫ t in b..x, d t) = (∫ t in 0..x, d t) at h₂
  have hg : gap*x = b - a := by dsimp [gap,a,b]; ring
  rw [hg]; linarith

theorem baseError_deriv_central {x : ℝ} (h : x ∈ Icc (-(1/2):ℝ) (1/2)) :
    deriv baseError x ≤ -(1/8) := by
  rw [(baseError_hasDerivAt x).deriv]
  have hc : 0 < (1:ℝ)/Real.sqrt 2 := by positivity
  have h1 : Real.exp (-((x/Real.sqrt 2)^2)/2) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (x/Real.sqrt 2)]
  have h2 := Real.add_one_le_exp (-(x^2)/2)
  have h3 := sq_le_sq' h.1 h.2
  nlinarith [mul_le_mul_of_nonneg_left h1 hc.le, inv_sqrt_lt.le]

end GaussianWitness

open MeasureTheory Set OMA.S_mo_453292
open scoped ContDiff

namespace GaussianWitness

/-- A sufficiently small perturbation with faster Gaussian decay has a unique
positive zero if the perturbation is positive at the origin. -/
theorem exists_error_root (E : ℝ → ℝ) (hE : ContDiff ℝ 1 E) (hE0 : 0 < E 0)
    (K : ℝ) (hK : ∀ x, |E x| ≤ K * tailWeight x) (limit : ℝ) (hlim : 0 < limit) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ limit ∧ ∃ r : ℝ, 0 < r ∧ soleZero (fun x => baseError x + ε * E x) r := by
  let S := Icc (-(1/2):ℝ) (1/2)
  have hS : S.Nonempty := ⟨0, by constructor <;> norm_num⟩
  obtain ⟨y, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hS (hE.continuous_deriv_one.abs.continuousOn)
  let N := max 1 (max K |deriv E y|)
  have hN : (0:ℝ) < N := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKN : K ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hDN {x : ℝ} (hx : x ∈ S) : deriv E x ≤ N :=
    (le_abs_self _).trans ((hmax hx).trans ((le_max_right _ _).trans (le_max_right _ _)))
  let ε := min limit (min (1/(16*N)) (gap/(4*N)))
  have hε : 0 < ε := lt_min hlim (lt_min (by positivity) (div_pos gap_pos (by positivity)))
  have hεlim : ε ≤ limit := min_le_left _ _
  have hεd : ε*N ≤ 1/16 := by
    have h : ε ≤ 1/(16*N) := le_trans (min_le_right _ _) (min_le_left _ _)
    have := (le_div_iff₀ (show 0 < 16*N by positivity)).mp h
    linarith only [this] -- normalized scalar products
  have hεgap : ε*N ≤ gap/4 := by
    have h : ε ≤ gap/(4*N) := le_trans (min_le_right _ _) (min_le_right _ _)
    have := (le_div_iff₀ (show 0 < 4*N by positivity)).mp h
    linarith only [this]
  let H (x : ℝ) := baseError x + ε*E x
  have hE' (x : ℝ) : HasDerivAt E (deriv E x) x := (hE.differentiable (by norm_num) x).hasDerivAt
  have hHderiv (x : ℝ) : HasDerivAt H (deriv baseError x + ε * deriv E x) x := by
    exact (baseError_hasDerivAt x).differentiableAt.hasDerivAt.add ((hE' x).const_mul ε)
  have hHcont : Continuous H := continuous_iff_continuousAt.mpr fun x => (hHderiv x).continuousAt
  have hneg {x : ℝ} (hx : 1/2 ≤ x) : H x < 0 := by
    have hbound : E x ≤ N*tailWeight x := (le_abs_self _).trans ((hK _).trans
      (mul_le_mul_of_nonneg_right hKN (tailWeight_pos _).le))
    have hsmall : ε*N < gap*x := lt_of_le_of_lt hεgap (by nlinarith [gap_pos, mul_le_mul_of_nonneg_left hx gap_pos.le])
    have hstrict := mul_lt_mul_of_pos_right hsmall (tailWeight_pos x)
    have h₁ := mul_le_mul_of_nonneg_left hbound hε.le
    have h₂ := baseError_tail (show 0 ≤ x by linarith)
    dsimp [H]; linarith only [hstrict, h₁, h₂]
  have hpos {x : ℝ} (hx : x ≤ -(1/2)) : 0 < H x := by
    have hb : -E x ≤ N*tailWeight x := (neg_le_abs _).trans ((hK _).trans
      (mul_le_mul_of_nonneg_right hKN (tailWeight_pos _).le))
    have hsmall : ε*N < gap*(-x) := lt_of_le_of_lt hεgap (by
      have ht : 1/2 ≤ -x := by linarith
      nlinarith [gap_pos, mul_le_mul_of_nonneg_left ht gap_pos.le])
    have hstrict := mul_lt_mul_of_pos_right hsmall (tailWeight_pos x)
    have h₁ := mul_le_mul_of_nonneg_left hb hε.le
    have h₂ := baseError_tail (show 0 ≤ -x by linarith)
    rw [baseError_odd, tailWeight_neg] at h₂
    dsimp [H]; linarith only [hstrict, h₁, h₂]
  have hAnti : StrictAntiOn H S := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hHcont.continuousOn
    intro x hx
    have hxS : x ∈ S := interior_subset hx
    rw [(hHderiv x).deriv]
    have := (mul_le_mul_of_nonneg_left (hDN hxS) hε.le).trans hεd
    linarith [baseError_deriv_central hxS]
  have hz : 0 < H 0 := by simpa [H, baseError] using mul_pos hε hE0
  have hh : H (1/2) < 0 := hneg le_rfl
  have hIV := intermediate_value_Icc' (show (0:ℝ) ≤ 1/2 by norm_num) hHcont.continuousOn
  obtain ⟨r, hr, hroot⟩ := hIV (show 0 ∈ Icc (H (1/2)) (H 0) from ⟨hh.le,hz.le⟩)
  have hrpos : 0 < r := lt_of_le_of_ne hr.1 (by rintro rfl; linarith only [hz,hroot])
  have hrS : r ∈ S := ⟨by linarith [hr.1],hr.2⟩
  refine ⟨ε,hε,hεlim,r,hrpos,?_⟩
  intro x
  constructor
  · intro hx
    change H x = 0 at hx
    have hxS : x ∈ S := ⟨by by_contra! hn; linarith [hpos hn.le], by by_contra! hn; linarith [hneg hn.le]⟩
    exact hAnti.injOn hxS hrS (hx.trans hroot.symm)
  · rintro rfl; exact hroot

end GaussianWitness

open MeasureTheory ProbabilityTheory GaussianZeroMoments
open OMA.S_mo_453292
namespace GaussianWitness

/-- A translate of the Gaussian kernel is bounded, so its product with any L¹ function is L¹. -/
theorem convolvable_of_integrable {h : ℝ → ℝ} (hg : Integrable h) : convolvable 1 h := by
  intro x
  apply hg.bdd_mul (c := (Real.sqrt (2 * Real.pi))⁻¹)
  · have : Continuous (kernel 1 x) := by unfold kernel gaussianPDFReal; fun_prop
    exact this.aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ kernel 1 x y from gaussianPDFReal_nonneg _ _ _)]
    simp only [kernel, one_pow, Real.toNNReal_one, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x-y)]))

private theorem monomial_integrable (n : ℕ) {a : ℝ} (ha : 0<a) :
    Integrable (fun x : ℝ => x^n * Real.exp (-a*x^2)) := by
  simpa only [Real.rpow_natCast] using
    integrable_rpow_mul_exp_neg_mul_sq (b:=a) (s:=(n:ℝ)) ha
      (by have := Nat.cast_nonneg (α:=ℝ) n; linarith)

theorem perturb_integrable : Integrable perturb := by
  apply (((monomial_integrable 0 (a:=1) (by norm_num)).add
      (monomial_integrable 2 (a:=1) (by norm_num))).add
        ((monomial_integrable 4 (a:=1) (by norm_num)).const_mul 3)).congr
  filter_upwards with x
  dsimp [perturb]; simp; ring

theorem perturbSecond_integrable : Integrable perturbSecond := by
  apply ((((monomial_integrable 2 (a:=1) (by norm_num)).const_mul 30).sub
      ((monomial_integrable 4 (a:=1) (by norm_num)).const_mul 50)).add
        ((monomial_integrable 6 (a:=1) (by norm_num)).const_mul 12)).congr
  filter_upwards with x
  dsimp [perturbSecond]; simp; ring

theorem baseSecond_integrable : Integrable (deriv (deriv base)) := by
  apply (monomial_integrable 1 (a:=1/2) (by norm_num)).neg.congr
  filter_upwards with x
  simp only [Pi.neg_apply, pow_one, base_second]
  rw [show -(1 / 2 : ℝ)*x^2 = -x^2/2 by ring]; ring

theorem convolvable_linear {f g : ℝ → ℝ} (hf : convolvable 1 f) (hg : convolvable 1 g) (ε : ℝ) :
    convolvable 1 (fun x => f x + ε*g x) := by
  intro x
  apply ((hf x).add ((hg x).const_mul ε)).congr
  filter_upwards with y
  dsimp; ring

theorem smooth_linear {f g : ℝ → ℝ} (hf : convolvable 1 f) (hg : convolvable 1 g) (ε x : ℝ) :
    smooth 1 (fun y => f y + ε*g y) x = smooth 1 f x + ε*smooth 1 g x := by
  unfold smooth
  rw [← integral_const_mul, ← integral_add (hf x) ((hg x).const_mul ε)]
  apply integral_congr_ae
  filter_upwards with y
  ring

theorem convolvable_perturb : convolvable 1 perturb := convolvable_of_integrable perturb_integrable

theorem convolvable_perturbSecond : convolvable 1 perturbSecond :=
  convolvable_of_integrable perturbSecond_integrable

theorem convolvable_witness_of_base (hb : convolvable 1 base) (ε : ℝ) :
    convolvable 1 (witness ε) := convolvable_linear hb convolvable_perturb ε

theorem convolvable_witnessSecond (ε : ℝ) : convolvable 1 (deriv (deriv (witness ε))) := by
  simpa only [witness_second, base_second] using
    convolvable_linear (convolvable_of_integrable baseSecond_integrable) convolvable_perturbSecond ε

end GaussianWitness

open MeasureTheory ProbabilityTheory GaussianZeroMoments OMA.S_mo_453292
open scoped ContDiff

namespace GaussianWitness

theorem convolvable_witness (ε : ℝ) : convolvable 1 (witness ε) :=
  convolvable_witness_of_base convolvable_base ε

theorem convolvable_witness_second (ε : ℝ) : convolvable 1 (deriv (deriv (witness ε))) :=
  convolvable_witnessSecond ε

private theorem convolvable_baseSecond_explicit :
    convolvable 1 (fun x : ℝ => -x * Real.exp (-(x^2)/2)) := by
  rw [← base_second]; exact convolvable_of_integrable baseSecond_integrable

private theorem base_second_average_zero : smooth 1 (fun x : ℝ => -x * Real.exp (-(x^2)/2)) 0 = 0 := by
  apply smooth_at_zero_of_odd
  intro x
  simp

theorem witness_smoothed_curvature_zero (ε : ℝ) : smooth 1 (deriv (deriv (witness ε))) 0 = 0 := by
  rw [witness_second, smooth_linear convolvable_baseSecond_explicit convolvable_perturbSecond ε 0,
    base_second_average_zero]
  have h : smooth 1 perturbSecond 0 = 0 := by
    simpa [smooth, kernel] using perturbSecond_average_zero
  rw [h]; ring

theorem witness_error_eq (ε x : ℝ) : smooth 1 (witness ε) x - witness ε x =
    (base (x/Real.sqrt 2) - base x) + ε * (smooth 1 perturb x - perturb x) := by
  change smooth 1 (fun t => base t + ε*perturb t) x - (base x + ε*perturb x) = _
  rw [smooth_linear convolvable_base convolvable_perturb ε x, smooth_base]
  ring

theorem perturb_error_pos : 0 < smooth 1 perturb 0 - perturb 0 := by
  apply sub_pos.mpr
  simpa [smooth, kernel] using perturb_average_gt_value


end GaussianWitness

open OMA.S_mo_453292 GaussianZeroMoments GaussianWitness GaussianConvolutionRoots GaussianZeroShift
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453292.main) := by
  let E (x : ℝ) := smooth 1 perturb x - perturb x
  obtain ⟨ε, hε, hsmall, r, hr, hroot⟩ := GaussianWitness.exists_error_root E
    (GaussianZeroShift.error_contDiff.of_le (by simp)) GaussianWitness.perturb_error_pos
    _ (fun x => by simpa only [E, tailWeight, neg_mul] using GaussianZeroShift.error_bound x)
    (1/10000) (by norm_num)
  obtain ⟨hs, hm, hv, ha, hz⟩ := witness_shape hε.le hsmall
  have hc : ContDiff ℝ ∞ (deriv (deriv (witness ε))) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hs).2).2
  have hcurv := soleZero_smoothed hc.continuous (convolvable_witness_second ε)
    (witness_second_left hε.le hsmall) (witness_second_right hε.le hsmall)
    (witness_smoothed_curvature_zero ε)
  have he : soleZero (fun x => smooth 1 (witness ε) x - witness ε x) r := by
    intro x
    change (smooth 1 (witness ε) x - witness ε x = 0) ↔ x = r
    rw [witness_error_eq]
    exact hroot x
  intro hcj
  have hbad := hcj (witness ε) 1 0 r (by norm_num) hs hm hv ha (convolvable_witness ε)
    (convolvable_witness_second ε) hz hcurv he
  exact (not_le_of_gt hr) (by simpa using hbad.2)
