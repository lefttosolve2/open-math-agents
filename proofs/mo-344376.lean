import OMAStatements.S_mo_344376

-- Problem: mo-344376 (statement written in this run, statements/mo-344376.lean)
-- Credit: @julianibarz

open Complex MeasureTheory Filter Set Topology

namespace OMA.Mellin344376

/-- Transform the positive half-line integral to Euler’s beta integral. -/
private lemma beta_substitution (s : ℂ) :
    (∫ y in Ioi (0 : ℝ), (y : ℂ) ^ s / (1 + y)) =
      Complex.betaIntegral (s + 1) (-s) := by
  let u : ℝ → ℝ := fun y => y / (1 + y)
  have hpos (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) : 0 < 1 + y := by
    have : 0 < y := hy
    linarith
  have hd (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt u ((1 + y) ^ 2)⁻¹ (Ioi 0) y := by
    have h := (hasDerivAt_id y).div ((hasDerivAt_id y).const_add 1) (hpos y hy).ne'
    have h' : HasDerivAt u ((1 * (1 + y) - y * 1) / (1 + y) ^ 2) y := h
    rw [one_mul, mul_one, add_sub_cancel_right, one_div] at h'
    exact h'.hasDerivWithinAt
  have hi : InjOn u (Ioi 0) := by
    intro y hy z hz he
    dsimp [u] at he
    have hh := (div_eq_div_iff (hpos y hy).ne' (hpos z hz).ne').mp he
    linarith [show y * z = z * y by ring]
  have himg : u '' Ioi 0 = Ioo 0 1 := by
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨div_pos hy (hpos y hy), (div_lt_one (hpos y hy)).2 (by linarith)⟩
    · intro hw
      have hw0 : 0 < w := hw.1
      have hw1 : 0 < 1 - w := sub_pos.mpr hw.2
      refine ⟨w / (1 - w), div_pos hw0 hw1, ?_⟩
      dsimp [u]
      rw [div_eq_iff (show 1 + w / (1 - w) ≠ 0 by positivity)]
      field_simp
      ring
  let f : ℝ → ℂ := fun w => (w : ℂ) ^ s * (1 - (w : ℂ)) ^ (-s - 1)
  have hc := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi f
  rw [himg] at hc
  unfold Complex.betaIntegral
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo]
  simp only [add_sub_cancel_right]
  rw [show (fun w : ℝ => (w : ℂ) ^ s * (1 - (w : ℂ)) ^ (-s - 1)) = f by rfl, hc]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hy0 : 0 < y := hy
  have hv : 0 < 1 + y := hpos y hy
  have hvC : (1 + (y : ℂ)) ≠ 0 := by exact_mod_cast hv.ne'
  have hu : 1 - u y = (1 + y)⁻¹ := by
    dsimp [u]
    field_simp
    ring
  dsimp only
  rw [abs_of_nonneg (by positivity), Complex.real_smul]
  dsimp [f]
  rw [← ofReal_one, ← ofReal_sub, hu]
  simp only [ofReal_inv]
  rw [inv_cpow_ofReal_nonneg hv.le, ← cpow_neg]
  dsimp only [u]
  rw [ofReal_div, div_cpow_ofReal_nonneg hy0.le hv.le]
  push_cast
  rw [show -(-s - 1) = s + 1 by ring, cpow_add _ _ hvC, cpow_one]
  have hn : (1 + (y : ℂ)) ^ s ≠ 0 := by
    exact cpow_ne_zero_iff.mpr (Or.inl hvC)
  field_simp [hvC, hn]

private lemma beta_kernel (s : ℂ) (hs : s.re = -1 / 2) :
    (∫ y in Ioi (0 : ℝ), (y : ℂ) ^ s / (1 + y)) =
      -(Real.pi : ℂ) / Complex.sin (Real.pi * s) := by
  rw [beta_substitution, Complex.betaIntegral_eq_Gamma_mul_div _ _
    (by simp [hs]; norm_num) (by simp [hs]; norm_num)]
  rw [show s + 1 + -s = 1 by ring, Complex.Gamma_one, div_one]
  rw [show -s = 1 - (s + 1) by ring, Complex.Gamma_mul_Gamma_one_sub]
  rw [mul_add, mul_one, Complex.sin_add]
  simp only [Complex.cos_pi, Complex.sin_pi, mul_neg_one, mul_zero, add_zero]
  ring

private noncomputable def logKernel (y : ℝ) : ℂ := (Real.log (1 + y) : ℂ)

private lemma log_bound_small {y : ℝ} (hy : 0 < y) :
    ‖logKernel y‖ ≤ y := by
  have hpos : 0 < 1 + y := by linarith
  rw [logKernel, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
  simpa using Real.log_le_sub_one_of_pos hpos

private lemma log_bound_large {y : ℝ} (hy : 1 ≤ y) :
    ‖logKernel y‖ ≤ 8 * y ^ (1 / 4 : ℝ) := by
  rw [logKernel, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
  have hpow : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 / 4 : ℝ) ≤ 1)
  calc
    Real.log (1 + y) ≤ (1 + y) ^ (1 / 4 : ℝ) / (1 / 4) :=
      Real.log_le_rpow_div (by linarith) (by norm_num)
    _ ≤ (2 * y) ^ (1 / 4 : ℝ) / (1 / 4) := by
      gcongr
      nlinarith
    _ ≤ 8 * y ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ y)]
      linarith [mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (by linarith : 0 ≤ y) (1 / 4 : ℝ))]

private lemma log_deriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt logKernel (1 / (1 + (y : ℂ))) y := by
  have hpos : 0 < 1 + y := by linarith
  have h := (Real.hasDerivAt_log hpos.ne').comp y ((hasDerivAt_id y).const_add 1)
  change HasDerivAt (fun z : ℝ => (Real.log (1 + z) : ℂ)) _ _
  simpa [id, add_comm, one_div] using h.ofReal_comp

private lemma powContinuousOn (z : ℂ) :
    ContinuousOn (fun y : ℝ => (y : ℂ) ^ z) (Ioi 0) := by
  intro y hy
  exact (Complex.continuousAt_ofReal_cpow_const y z (.inr (ne_of_gt hy))).continuousWithinAt

private lemma logContinuousOn : ContinuousOn logKernel (Ioi 0) :=
  fun _ hy => (log_deriv hy).continuousAt.continuousWithinAt

private lemma log_mellin_conv (s : ℂ) (hs : s.re = -1 / 2) :
    MellinConvergent logKernel s := by
  have hm : ContinuousOn (fun y : ℝ => (y : ℂ) ^ (s - 1) * logKernel y) (Ioi 0) :=
    (powContinuousOn (s - 1)).mul logContinuousOn
  simp only [MellinConvergent, smul_eq_mul]
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
  apply IntegrableOn.union
  · refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (r := (-1 / 2 : ℝ)) (by norm_num)).1.mono'
      ((hm.mono (by intro y hy; exact hy.1)).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy0 : 0 < y := hy.1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.sub_re, Complex.one_re, hs]
    calc
      y ^ ((-1 / 2 : ℝ) - 1) * ‖logKernel y‖ ≤ y ^ ((-1 / 2 : ℝ) - 1) * y :=
        mul_le_mul_of_nonneg_left (log_bound_small hy0) (Real.rpow_nonneg hy0.le _)
      _ = _ := by
        conv_lhs => arg 2; rw [← Real.rpow_one y]
        rw [← Real.rpow_add hy0]
        norm_num
  · refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 / 4 : ℝ) < -1)
      (by norm_num : (0 : ℝ) < 1)).const_mul 8).mono'
      ((hm.mono (Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy1 : 1 < y := hy
    have hy0 : 0 < y := by linarith
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.sub_re, Complex.one_re, hs]
    calc
      y ^ ((-1 / 2 : ℝ) - 1) * ‖logKernel y‖ ≤
          y ^ ((-1 / 2 : ℝ) - 1) * (8 * y ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (log_bound_large hy1.le) (Real.rpow_nonneg hy0.le _)
      _ = 8 * y ^ (-5 / 4 : ℝ) := by
        rw [mul_left_comm, ← Real.rpow_add hy0]
        norm_num

private lemma rational_conv (s : ℂ) (hs : s.re = -1 / 2) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ s / (1 + y)) (Ioi 0) := by
  have hnorm {y : ℝ} (hy : 0 < y) :
      ‖(y : ℂ) ^ s / (1 + y)‖ = y ^ (-1 / 2 : ℝ) / (1 + y) := by
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy, hs,
      ← ofReal_one, ← ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hm : ContinuousOn (fun y : ℝ => (y : ℂ) ^ s / (1 + y)) (Ioi 0) :=
    (powContinuousOn s).div (by fun_prop) (fun y hy => by
      have : 0 < y := hy
      exact_mod_cast (show (1 : ℝ) + y ≠ 0 by linarith))
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
  apply IntegrableOn.union
  · refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (r := (-1 / 2 : ℝ)) (by norm_num)).1.mono'
      ((hm.mono (by intro y hy; exact hy.1)).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [hnorm hy.1, div_le_iff₀ (by linarith [hy.1])]
    exact le_mul_of_one_le_right (Real.rpow_nonneg hy.1.le _) (by linarith [hy.1])
  · refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1)
      (by norm_num : (0 : ℝ) < 1)).mono'
      ((hm.mono (Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy1 : 1 < y := hy
    have hy0 : 0 < y := by linarith
    rw [hnorm hy0]
    calc
      y ^ (-1 / 2 : ℝ) / (1 + y) ≤ y ^ (-1 / 2 : ℝ) / y :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hy0.le _) hy0 (by linarith)
      _ = y ^ (-3 / 2 : ℝ) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hy0]
        norm_num

/-- Integrate the derivative of the product whose boundary terms vanish. -/
private lemma log_times_pow_integral (s : ℂ) (hs : s.re = -1 / 2) :
    s * mellin logKernel s + (∫ y in Ioi (0 : ℝ), (y : ℂ) ^ s / (1 + y)) = 0 := by
  let F : ℝ → ℂ := fun y => (y : ℂ) ^ s * logKernel y
  let D : ℝ → ℂ := fun y => s * ((y : ℂ) ^ (s - 1) * logKernel y) + (y : ℂ) ^ s / (1 + y)
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have hD (y : ℝ) (hy : 0 < y) : HasDerivAt F (D y) y := by
    have h := (hasDerivAt_ofReal_cpow_const hy.ne' hs0).mul (log_deriv hy)
    have he : D y = (s * (y : ℂ) ^ (s - 1)) * logKernel y +
        (y : ℂ) ^ s * (1 / (1 + (y : ℂ))) := by
      dsimp [D]
      ring
    rw [he]
    exact h
  have hF0 : F 0 = 0 := by simp [F, logKernel]
  have hFbound {y : ℝ} (hy : 0 < y) :
      ‖F y‖ = y ^ (-1 / 2 : ℝ) * ‖logKernel y‖ := by
    simp only [F, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy, hs]
  have hsmall {y : ℝ} (hy : 0 < y) : ‖F y‖ ≤ y ^ (1 / 2 : ℝ) := by
    rw [hFbound hy]
    calc
      y ^ (-1 / 2 : ℝ) * ‖logKernel y‖ ≤ y ^ (-1 / 2 : ℝ) * y :=
        mul_le_mul_of_nonneg_left (log_bound_small hy) (Real.rpow_nonneg hy.le _)
      _ = _ := by
        conv_lhs => arg 2; rw [← Real.rpow_one y]
        rw [← Real.rpow_add hy]
        norm_num
  have hlarge {y : ℝ} (hy : 1 < y) : ‖F y‖ ≤ 8 * y ^ (-1 / 4 : ℝ) := by
    have hy0 : 0 < y := by linarith
    rw [hFbound hy0]
    calc
      y ^ (-1 / 2 : ℝ) * ‖logKernel y‖ ≤ y ^ (-1 / 2 : ℝ) * (8 * y ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (log_bound_large hy.le) (Real.rpow_nonneg hy0.le _)
      _ = _ := by rw [mul_left_comm, ← Real.rpow_add hy0]; norm_num
  have hFc : ContinuousOn F (Icc 0 1) := by
    intro y hy
    by_cases hy0 : y = 0
    · subst y
      rw [ContinuousWithinAt, hF0, tendsto_zero_iff_norm_tendsto_zero]
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.mono self_mem_nhdsWithin fun y hy => ?_)
      · have hh := (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto
        simpa using hh.mono_left nhdsWithin_le_nhds
      · rcases eq_or_lt_of_le hy.1 with (rfl | hy')
        · simp [hF0]
        · simpa [one_div] using hsmall hy'
    · exact (hD y (lt_of_le_of_ne hy.1 (Ne.symm hy0))).continuousAt.continuousWithinAt
  have hFt : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_gt_atTop (1 : ℝ)).mono fun _ hy => hlarge hy)
    simpa [neg_div, one_div] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 8
  have hM : IntegrableOn (fun y : ℝ => (y : ℂ) ^ (s - 1) * logKernel y) (Ioi 0) := by
    simpa only [MellinConvergent, smul_eq_mul] using log_mellin_conv s hs
  have hR := rational_conv s hs
  have hDi : IntegrableOn D (Ioi 0) := (hM.const_mul s).add hR
  have hD1 : IntervalIntegrable D volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).2
      (hDi.mono_set fun _ hy => hy.1)
  have h1 : (∫ y in 0..1, D y) = F 1 - F 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hFc
      (fun y hy => hD y hy.1) hD1
  have h2 : (∫ y in Ioi (1 : ℝ), D y) = 0 - F 1 :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun y hy => hD y (zero_lt_one.trans_le hy))
      (hDi.mono_set (Ioi_subset_Ioi zero_le_one)) hFt
  have htot : (∫ y in Ioi (0 : ℝ), D y) = 0 := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1),
      setIntegral_union (by
        apply Set.disjoint_left.2
        intro y hy hz
        exact not_lt_of_ge hy.2 hz) measurableSet_Ioi hD1.1
        (hDi.mono_set (Ioi_subset_Ioi zero_le_one)),
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), h1, h2, hF0]
    ring
  simpa only [D, integral_add (hM.const_mul s) hR, integral_const_mul, mellin, smul_eq_mul]
    using htot

private lemma log_mellin (s : ℂ) (hs : s.re = -1 / 2) :
    mellin logKernel s = (Real.pi : ℂ) / (s * Complex.sin (Real.pi * s)) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have h := log_times_pow_integral s hs
  rw [beta_kernel s hs, neg_div] at h
  have hM : s * mellin logKernel s = (Real.pi : ℂ) / Complex.sin (Real.pi * s) :=
    eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using h)
  calc
    mellin logKernel s = (s * mellin logKernel s) / s := by
      rw [mul_comm, mul_div_cancel_right₀ _ hs0]
    _ = _ := by rw [hM, div_div, mul_comm (Complex.sin _)]

private noncomputable def line (t : ℝ) : ℂ := (-1 / 2 : ℂ) + (t : ℂ) * I

private lemma line_cast (t : ℝ) : ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I = line t := by
  push_cast
  rfl

private lemma line_re (t : ℝ) : (line t).re = -1 / 2 := by
  simp [line]

private lemma line_im (t : ℝ) : (line t).im = t := by
  simp [line]

private lemma line_ne (t : ℝ) : line t ≠ 0 := by
  intro h
  have := line_re t
  rw [h, zero_re] at this
  norm_num at this

private lemma sin_line (t : ℝ) :
    Complex.sin (Real.pi * line t) = -(Real.cosh (Real.pi * t) : ℂ) := by
  rw [show (Real.pi : ℂ) * line t = -(Real.pi / 2 : ℂ) + ((Real.pi * t : ℝ) : ℂ) * I by
    simp only [line, ofReal_mul]; ring]
  rw [Complex.sin_add, Complex.sin_neg, Complex.cos_neg, Complex.sin_pi_div_two,
    Complex.cos_pi_div_two, Complex.cos_mul_I, ← Complex.ofReal_cosh]
  ring

private lemma cosh_half_abs (t : ℝ) : |t| / 2 ≤ Real.cosh (Real.pi * t) := by
  have he := Real.add_one_le_exp (Real.pi * |t|)
  have hp := mul_le_mul_of_nonneg_right (by linarith [Real.one_le_pi_div_two] : 1 ≤ Real.pi) (abs_nonneg t)
  have hc : Real.cosh (Real.pi * |t|) = Real.cosh (Real.pi * t) := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, mul_neg, Real.cosh_neg]
  rw [← hc, Real.cosh_eq]
  linarith [Real.exp_pos (-(Real.pi * |t|))]

/-- Control the transform on the contour by an integrable rational majorant. -/
private lemma kernel_vertical :
    Integrable (fun t : ℝ => (Real.pi : ℂ) / (line t * Complex.sin (Real.pi * line t))) := by
  have hw : Continuous line := by unfold line; fun_prop
  have hsin (t : ℝ) : Complex.sin (Real.pi * line t) ≠ 0 := by
    rw [sin_line]
    exact neg_ne_zero.mpr (ofReal_ne_zero.mpr (by linarith [Real.one_le_cosh (Real.pi * t)]))
  have hc : Continuous (fun t : ℝ => (Real.pi : ℂ) / (line t * Complex.sin (Real.pi * line t))) := by
    apply continuous_const.div (hw.mul (Complex.continuous_sin.comp (continuous_const.mul hw)))
    intro t
    exact mul_ne_zero (line_ne t) (hsin t)
  refine (integrable_inv_one_add_sq.const_mul (4 * Real.pi)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  have h1 : (1 / 2 : ℝ) ≤ ‖line t‖ := by
    have h := Complex.abs_re_le_norm (line t)
    rw [line_re, abs_of_nonpos (by norm_num : (-1 / 2 : ℝ) ≤ 0)] at h
    linarith
  have ht : |t| ≤ ‖line t‖ := by
    simpa only [line_im] using Complex.abs_im_le_norm (line t)
  have hc1 := Real.one_le_cosh (Real.pi * t)
  have ha := mul_le_mul h1 hc1 zero_le_one (norm_nonneg (line t))
  have hb := mul_le_mul ht (cosh_half_abs t) (by positivity) (norm_nonneg (line t))
  rw [show |t| * (|t| / 2) = t ^ 2 / 2 by
    calc
      |t| * (|t| / 2) = |t| ^ 2 / 2 := by ring
      _ = _ := by rw [sq_abs]] at hb
  have hden : 1 + t ^ 2 ≤ 4 * (‖line t‖ * Real.cosh (Real.pi * t)) := by linarith
  simp only [norm_div, norm_mul, sin_line, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg Real.pi_pos.le, abs_of_nonneg (by linarith : 0 ≤ Real.cosh (Real.pi * t))]
  change Real.pi / (‖line t‖ * Real.cosh (Real.pi * t)) ≤ 4 * Real.pi * (1 + t ^ 2)⁻¹
  rw [← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_left hden Real.pi_pos.le]

private lemma pointwise (x y : ℝ) (hx : 1 < x) (hy : y = 2 / (x - 1)) (t : ℝ) :
    OMA.S_mo_344376.integrand x (line t) =
      (1 / (2 * Real.pi) : ℂ) * ((y : ℂ) ^ (-(line t)) * mellin logKernel (line t)) := by
  have hx' : 0 < x - 1 := sub_pos.mpr hx
  have hpow : (y : ℂ) ^ (-(line t)) = ((x : ℂ) - 1) ^ (line t) / (2 : ℂ) ^ (line t) := by
    rw [hy, ofReal_div, div_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) hx'.le,
      cpow_neg, cpow_neg, ofReal_sub, ofReal_one, ofReal_ofNat]
    simp [div_eq_mul_inv, mul_comm]
  rw [OMA.S_mo_344376.integrand, hpow, log_mellin _ (line_re _),
    cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), cpow_one]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have htwo : (2 : ℂ) ^ line t ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have hsin : Complex.sin (Real.pi * line t) ≠ 0 := by
    rw [sin_line]
    exact neg_ne_zero.mpr (ofReal_ne_zero.mpr (by linarith [Real.one_le_cosh (Real.pi * t)]))
  field_simp [hpi, htwo, hsin, line_ne]

private theorem limit_integral (x : ℝ) (hx : 1 < x) :
    Tendsto (fun T : ℝ => OMA.S_mo_344376.truncated x T) atTop
      (𝓝 ((Real.log ((x - 1) / (x + 1)) : ℝ) : ℂ)) := by
  let y : ℝ := 2 / (x - 1)
  have hy : 0 < y := div_pos (by norm_num) (sub_pos.mpr hx)
  have hv : VerticalIntegrable (mellin logKernel) (-1 / 2) := by
    unfold VerticalIntegrable
    simp_rw [line_cast]
    change Integrable (fun t : ℝ => mellin logKernel (line t))
    simp_rw [fun t : ℝ => log_mellin (line t) (line_re t)]
    exact kernel_vertical
  have hconv : MellinConvergent logKernel ((-1 / 2 : ℝ) : ℂ) :=
    log_mellin_conv _ (by simp)
  have hyc : ContinuousAt logKernel y :=
    (logContinuousOn y hy).continuousAt (Ioi_mem_nhds hy)
  have hInv := mellinInv_mellin_eq (-1 / 2) logKernel hy hconv hv hyc
  have hInt : Integrable (fun t : ℝ => (y : ℂ) ^ (-line t) * mellin logKernel (line t)) := by
    unfold VerticalIntegrable at hv
    simp_rw [line_cast] at hv
    have hline : Continuous (fun t : ℝ => -line t) := by unfold line; fun_prop
    have hc := hline.const_cpow (Or.inl (ofReal_ne_zero.mpr hy.ne'))
    refine (hv.norm.const_mul (y ^ (1 / 2 : ℝ))).mono'
      (hc.aestronglyMeasurable.mul hv.aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
    change ‖(y : ℂ) ^ (-line t) * mellin logKernel (line t)‖ ≤
      y ^ (1 / 2 : ℝ) * ‖mellin logKernel (line t)‖
    simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy, neg_re, line_re]
    norm_num
  have hI : Integrable (fun t : ℝ => OMA.S_mo_344376.integrand x (line t)) := by
    simp_rw [pointwise x y hx rfl]
    exact hInt.const_mul _
  have hFull : (∫ t : ℝ, OMA.S_mo_344376.integrand x (line t)) = logKernel y := by
    simp_rw [pointwise x y hx rfl]
    rw [integral_const_mul]
    unfold mellinInv at hInv
    simp_rw [line_cast] at hInv
    simpa only [Complex.real_smul, smul_eq_mul, ofReal_div, ofReal_one,
      ofReal_mul, ofReal_ofNat] using hInv
  have hl := (intervalIntegral_tendsto_integral hI
    (tendsto_neg_atTop_atBot : Tendsto (fun T : ℝ => -T) atTop atBot) tendsto_id).neg
  rw [hFull] at hl
  have hlog : -logKernel y = (Real.log ((x - 1) / (x + 1)) : ℂ) := by
    unfold logKernel
    rw [← Complex.ofReal_neg, ← Real.log_inv]
    have hsub : x - 1 ≠ 0 := (sub_pos.mpr hx).ne'
    have hy' : 1 + y = (x + 1) / (x - 1) := by
      dsimp [y]
      field_simp [hsub]
      ring
    rw [hy', inv_div]
  rw [hlog] at hl
  refine hl.congr (fun T => ?_)
  unfold OMA.S_mo_344376.truncated line
  rw [intervalIntegral.integral_mul_const, mul_comm I, mul_assoc, I_mul_I, mul_neg_one]
  rfl

end OMA.Mellin344376

theorem OMA.solution : type_of% @OMA.S_mo_344376.main := by
  exact OMA.Mellin344376.limit_integral
