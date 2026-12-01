import OMAStatements.S_mo_295345
import Mathlib

open MeasureTheory Set Filter Topology

lemma cpowExp (x : ℝ) (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ w = Complex.exp ((Real.log x : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hx.ne'), Complex.ofReal_log hx.le]

lemma derivU (t : ℝ) (h : 1 + t ≠ 0) :
    HasDerivAt (fun x : ℝ => x / (1 + x)) (1 / (1 + t) ^ 2) t :=
  ((hasDerivAt_id t).div ((hasDerivAt_id t).const_add 1) h).congr_deriv
    (by simp only [id_eq]; ring)

lemma limU : Tendsto (fun x : ℝ => x / (1 + x)) atTop (𝓝 1) := by
  have h := (tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).const_sub 1
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have h2 : 1 + t ≠ 0 := by positivity
  show 1 - (1 + t)⁻¹ = t / (1 + t)
  rw [eq_div_iff h2, sub_mul, inv_mul_cancel₀ h2]
  ring

lemma sqExp (t : ℝ) (h2 : 0 < 1 + t) :
    1 / (1 + t) ^ 2 = Real.exp (-(2 * Real.log (1 + t))) := by
  rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log h2]
  ring

lemma betaInt (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (r - 1) * (1 + t) ^ (-(r + 1))) (Ioi 0) := by
  refine integrableOn_Ioi_deriv_of_nonneg (g := fun t => (t / (1 + t)) ^ r / r) ?_
    (fun t ht => ?_) (fun t ht => ?_) ((limU.rpow_const (Or.inl one_ne_zero)).div_const r)
  · exact (((derivU 0 (by norm_num)).continuousAt.rpow_const
      (Or.inr hr.le)).div_const r).continuousWithinAt
  · have ht' : 0 < t := ht
    have h2 : 0 < 1 + t := by positivity
    have hu : 0 < t / (1 + t) := by positivity
    refine (((derivU t h2.ne').rpow_const (Or.inl hu.ne')).div_const r).congr_deriv ?_
    rw [sqExp t h2, mul_comm (Real.exp _) r, mul_assoc, mul_div_cancel_left₀ _ hr.ne',
      Real.rpow_def_of_pos hu, Real.rpow_def_of_pos ht', Real.rpow_def_of_pos h2,
      Real.log_div ht'.ne' h2.ne']
    simp only [← Real.exp_add]
    congr 1
    ring
  · have ht' : 0 < t := ht
    positivity

lemma betaVal (w : ℂ) (hw : 0 < w.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) * ((1 + t : ℝ) : ℂ) ^ (-(w + 1)) = 1 / w := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  have hi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (w - 1) * ((1 + t : ℝ) : ℂ) ^ (-(w + 1)))
      (Ioi 0) := by
    refine (betaInt _ hw).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have h2 : 0 < 1 + t := by positivity
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht',
      Complex.norm_cpow_eq_rpow_re_of_pos h2]
    simp
  have hc0 : ContinuousAt (fun t : ℝ => ((t / (1 + t) : ℝ) : ℂ) ^ w) 0 :=
    ContinuousAt.comp (g := fun a : ℝ => (a : ℂ) ^ w)
      (Complex.continuousAt_ofReal_cpow_const _ w (Or.inl hw))
      (derivU 0 (by norm_num)).continuousAt
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => ((t / (1 + t) : ℝ) : ℂ) ^ w / w)
      ((t : ℂ) ^ (w - 1) * ((1 + t : ℝ) : ℂ) ^ (-(w + 1))) t := by
    intro t ht
    have ht' : 0 < t := ht
    have h2 : 0 < 1 + t := by positivity
    have hu : 0 < t / (1 + t) := by positivity
    have h1 := ((hasDerivAt_id ((t / (1 + t) : ℝ) : ℂ)).cpow_const (c := w)
      (Complex.ofReal_mem_slitPlane.2 hu)).comp_ofReal
    refine ((h1.scomp t (derivU t h2.ne')).div_const w).congr_deriv ?_
    simp only [id_eq]
    rw [Complex.real_smul, mul_one, mul_div_assoc, mul_div_cancel_left₀ _ hw0,
      sqExp t h2, Complex.ofReal_exp, cpowExp _ hu, cpowExp _ ht', cpowExp _ h2,
      Real.log_div ht'.ne' h2.ne']
    simp only [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (hc0.div_const w).continuousWithinAt hd hi
    (((Complex.continuousAt_ofReal_cpow_const 1 w (Or.inl hw)).tendsto.comp limU).div_const w)
  rw [h]
  simp [Complex.zero_cpow hw0]

theorem OMA.solution : type_of% @OMA.S_mo_295345.main := by
  intro m s hm hs
  have hc : 0 < Real.pi * m := mul_pos Real.pi_pos hm
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → ℂ, F = fun (y t : ℝ) => (y : ℂ) ^ (s + 1 / 2 - 1) *
      Complex.exp (-(((Real.pi * m * (2 + t + 1 / t) : ℝ) : ℂ) * (y : ℂ))) *
      (t : ℂ) ^ (s - 3 / 2) := ⟨_, rfl⟩
  have he' : ∀ t : ℝ, 0 < t →
      1 / (Real.pi * m * (2 + t + 1 / t)) = t / (Real.pi * m * (1 + t) ^ 2) := by
    intro t ht
    have e : Real.pi * m * (2 + t + 1 / t) = Real.pi * m * (1 + t) ^ 2 / t := by
      rw [eq_div_iff ht.ne']
      linear_combination (Real.pi * m) * (mul_one_div_cancel ht.ne' : t * (1 / t) = 1)
    rw [e, one_div_div]
  have hn : ∀ t ∈ Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), ‖F y t‖ =
      Real.Gamma (s.re + 1 / 2) * (Real.pi * m) ^ (-(s.re + 1 / 2)) *
        (t ^ (2 * s.re - 1) * (1 + t) ^ (-(2 * s.re + 1))) := by
    intro t ht
    have ht' : 0 < t := ht
    have h2 : 0 < 1 + t := by positivity
    have h3 : 0 < t / (Real.pi * m * (1 + t) ^ 2) := by positivity
    have hr : 0 < Real.pi * m * (2 + t + 1 / t) := mul_pos hc (by positivity)
    have h4 : (s + 1 / 2 - 1).re = s.re + 1 / 2 - 1 := by norm_num
    have h5 : (s - 3 / 2).re = s.re - 3 / 2 := by norm_num
    have R : (t / (Real.pi * m * (1 + t) ^ 2)) ^ (s.re + 1 / 2) * t ^ (s.re - 3 / 2) =
        (Real.pi * m) ^ (-(s.re + 1 / 2)) *
          (t ^ (2 * s.re - 1) * (1 + t) ^ (-(2 * s.re + 1))) := by
      simp only [Real.rpow_def_of_pos h3, Real.rpow_def_of_pos ht', Real.rpow_def_of_pos hc,
        Real.rpow_def_of_pos h2]
      rw [Real.log_div ht'.ne' (mul_pos hc (pow_pos h2 2)).ne',
        Real.log_mul hc.ne' (pow_pos h2 2).ne', Real.log_pow]
      simp only [← Real.exp_add]
      congr 1
      push_cast
      ring
    have step : ∫ y in Ioi (0 : ℝ), ‖F y t‖ = ∫ y in Ioi (0 : ℝ),
        (y ^ (s.re + 1 / 2 - 1) * Real.exp (-(Real.pi * m * (2 + t + 1 / t) * y))) *
          t ^ (s.re - 3 / 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
      have hy' : 0 < y := hy
      simp only [hF]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy',
        Complex.norm_cpow_eq_rpow_re_of_pos ht', Complex.norm_exp, h4, h5,
        ← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_re]
    rw [step, integral_mul_const,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hr, he' t ht', mul_right_comm, R]
    ring
  have hmeas : Measurable (Function.uncurry F) := by
    subst hF
    unfold Function.uncurry
    fun_prop
  have hI : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      have h1 : Integrable (fun y => ‖F y t‖) (volume.restrict (Ioi (0 : ℝ))) := by
        refine Integrable.of_integral_ne_zero ?_
        rw [hn t ht]
        exact (mul_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
          (Real.rpow_pos_of_pos hc _)) (by positivity)).ne'
      have h6 : AEStronglyMeasurable (fun y => F y t) (volume.restrict (Ioi (0 : ℝ))) :=
        (hmeas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      exact (integrable_norm_iff h6).1 h1
    · refine ((betaInt (2 * s.re) (by linarith)).const_mul
        (Real.Gamma (s.re + 1 / 2) * (Real.pi * m) ^ (-(s.re + 1 / 2)))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hn t ht).symm
  have key : ∀ y ∈ Ioi (0 : ℝ), Complex.exp (-(2 * (Real.pi : ℂ) * (m : ℂ) * (y : ℂ))) *
      (y : ℂ) ^ (s + 1 / 2) *
        OMA.S_mo_295345.whittakerK (s - 1 / 2) (2 * Real.pi * |m| * y) / (y : ℂ) =
      ∫ t in Ioi (0 : ℝ), F y t := by
    intro y hy
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hy)
    unfold OMA.S_mo_295345.whittakerK
    rw [← integral_const_mul, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt ht)
    have he : Complex.exp (-(((Real.pi * m * (2 + t + 1 / t) : ℝ) : ℂ) * (y : ℂ))) =
        Complex.exp (-(2 * (Real.pi : ℂ) * (m : ℂ) * (y : ℂ))) *
        Complex.exp (-(((t : ℂ) + 1 / (t : ℂ)) * (((2 * Real.pi * m * y : ℝ) : ℂ) / 2))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [hF]
    rw [abs_of_pos hm, he, show s - 3 / 2 = s - 1 / 2 - 1 by ring,
      Complex.cpow_sub (s - 1 / 2) 1 ht0, Complex.cpow_sub (s + 1 / 2) 1 hy0,
      Complex.cpow_one, Complex.cpow_one]
    ring
  constructor
  · exact IntegrableOn.congr_fun hI.integral_prod_left (fun y hy => (key y hy).symm)
      measurableSet_Ioi
  · refine (setIntegral_congr_fun measurableSet_Ioi key).trans ?_
    rw [integral_integral_swap hI]
    have hin : ∀ t ∈ Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), F y t =
        Complex.Gamma (s + 1 / 2) * ((Real.pi * m : ℝ) : ℂ) ^ (-(s + 1 / 2)) *
          ((t : ℂ) ^ (2 * s - 1) * ((1 + t : ℝ) : ℂ) ^ (-(2 * s + 1))) := by
      intro t ht
      have ht' : 0 < t := ht
      have h2 : 0 < 1 + t := by positivity
      have h3 : 0 < t / (Real.pi * m * (1 + t) ^ 2) := by positivity
      have hr : 0 < Real.pi * m * (2 + t + 1 / t) := mul_pos hc (by positivity)
      have C : ((t / (Real.pi * m * (1 + t) ^ 2) : ℝ) : ℂ) ^ (s + 1 / 2) *
          (t : ℂ) ^ (s - 3 / 2) = ((Real.pi * m : ℝ) : ℂ) ^ (-(s + 1 / 2)) *
            ((t : ℂ) ^ (2 * s - 1) * ((1 + t : ℝ) : ℂ) ^ (-(2 * s + 1))) := by
        simp only [cpowExp _ h3, cpowExp _ ht', cpowExp _ hc, cpowExp _ h2]
        rw [Real.log_div ht'.ne' (mul_pos hc (pow_pos h2 2)).ne',
          Real.log_mul hc.ne' (pow_pos h2 2).ne', Real.log_pow]
        simp only [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have h7 : 1 / ((Real.pi * m * (2 + t + 1 / t) : ℝ) : ℂ) =
          ((t / (Real.pi * m * (1 + t) ^ 2) : ℝ) : ℂ) := by
        rw [← he' t ht', Complex.ofReal_div, Complex.ofReal_one]
      have h8 : 0 < (s + 1 / 2).re := by
        have h9 : (s + 1 / 2).re = s.re + 1 / 2 := by norm_num
        rw [h9]
        linarith
      simp only [hF]
      rw [integral_mul_const, Complex.integral_cpow_mul_exp_neg_mul_Ioi h8 hr, h7,
        mul_right_comm, C]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hin, integral_const_mul,
      betaVal (2 * s) (by simpa using hs), Complex.cpow_neg]
    ring
