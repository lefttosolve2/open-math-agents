import OMAStatements.S_mo_422484

namespace OMA.X_mo_422484

noncomputable def hfun (b c x : ℝ) : ℝ := 1 + c * (Real.exp (b * x) + Real.exp (-(b * x)))

theorem hfun_pos (b c x : ℝ) (hc : 0 < c) : 0 < hfun b c x := by
  unfold hfun; positivity

noncomputable def D1 (v b c x : ℝ) : ℝ :=
  -(x / v) + c * (Real.exp (b * x) * b + Real.exp (-(b * x)) * -b) / hfun b c x

theorem hasDeriv_f (K v b c x : ℝ) (hv : v ≠ 0) (hc : 0 < c) :
    HasDerivAt (fun x => K - x ^ 2 / (2 * v) + Real.log (hfun b c x)) (D1 v b c x) x := by
  have e1 : HasDerivAt (fun x => b * x) b x := by simpa using (hasDerivAt_id x).const_mul b
  have e2 := e1.exp
  have e3 := e1.neg.exp
  have e4 := ((e2.add e3).const_mul c).const_add 1
  have e5 := e4.log (hfun_pos b c x hc).ne'
  have e6 : HasDerivAt (fun x : ℝ => x ^ 2 / (2 * v)) (x / v) x := by
    have := (hasDerivAt_pow 2 x).div_const (2 * v)
    refine this.congr_deriv ?_
    norm_num
    field_simp
  have := (e6.const_sub K).add e5
  unfold D1
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  · simp [hfun]
  · simp [hfun]

noncomputable def D2 (v b c x : ℝ) : ℝ :=
  -1 / v + b ^ 2 * (c * (Real.exp (b * x) + Real.exp (-(b * x))) + 4 * c ^ 2) / hfun b c x ^ 2

theorem hasDeriv_D1 (v b c x : ℝ) (hv : v ≠ 0) (hc : 0 < c) :
    HasDerivAt (D1 v b c) (D2 v b c x) x := by
  have e1 : HasDerivAt (fun x => b * x) b x := by simpa using (hasDerivAt_id x).const_mul b
  have e2 := e1.exp
  have e3 := e1.neg.exp
  have eh : HasDerivAt (hfun b c) (c * (Real.exp (b * x) * b + Real.exp (-(b * x)) * -b)) x := by
    have := ((e2.add e3).const_mul c).const_add 1
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    · simp
    · simp [hfun]
  have en : HasDerivAt (fun x => c * (Real.exp (b * x) * b + Real.exp (-(b * x)) * -b))
      (c * (Real.exp (b * x) * b * b + Real.exp (-(b * x)) * -b * -b)) x := by
    have := ((e2.mul_const b).add (e3.mul_const (-b))).const_mul c
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    · simp
    · simp
  have ed := en.div eh (hfun_pos b c x hc).ne'
  have ex : HasDerivAt (fun x : ℝ => -(x / v)) (-(1 / v)) x := ((hasDerivAt_id x).div_const v).neg
  have := ex.add ed
  have hE : Real.exp (-(b * x)) = (Real.exp (b * x))⁻¹ := Real.exp_neg _
  have hpos := hfun_pos b c x hc
  unfold D2
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  · unfold hfun at hpos ⊢
    rw [hE] at hpos ⊢
    have hE0 : 0 < Real.exp (b * x) := Real.exp_pos _
    field_simp
    ring
  · simp [D1]

open MeasureTheory ProbabilityTheory

noncomputable def mix (w0 w1 a : ℝ) (v : NNReal) (x : ℝ) : ℝ :=
  w0 * gaussianPDFReal 0 v x + w1 * gaussianPDFReal a v x + w1 * gaussianPDFReal (-a) v x

theorem mix_eq (w0 w1 a : ℝ) (v : NNReal) (hv : (v : ℝ) ≠ 0) (hw0 : w0 ≠ 0) (x : ℝ) :
    mix w0 w1 a v x = (w0 * (Real.sqrt (2 * Real.pi * v))⁻¹) * Real.exp (-x ^ 2 / (2 * v)) *
      hfun (a / v) (w1 * Real.exp (-a ^ 2 / (2 * v)) / w0) x := by
  simp only [mix, gaussianPDFReal, hfun]
  have h0 : Real.exp (-(x - 0) ^ 2 / (2 * v)) = Real.exp (-x ^ 2 / (2 * v)) := by simp
  have h1 : Real.exp (-(x - a) ^ 2 / (2 * v)) =
      Real.exp (-x ^ 2 / (2 * v)) * Real.exp (a / v * x) * Real.exp (-a ^ 2 / (2 * v)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  have h2 : Real.exp (-(x - -a) ^ 2 / (2 * v)) =
      Real.exp (-x ^ 2 / (2 * v)) * Real.exp (-(a / v * x)) * Real.exp (-a ^ 2 / (2 * v)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  rw [h0, h1, h2]
  field_simp
  ring

theorem log_mix (w0 w1 a : ℝ) (v : NNReal) (hv : (v : ℝ) ≠ 0) (hw0 : 0 < w0) (hw1 : 0 < w1) :
    (fun x => Real.log (mix w0 w1 a v x)) = fun x =>
      Real.log (w0 * (Real.sqrt (2 * Real.pi * v))⁻¹) - x ^ 2 / (2 * v) +
        Real.log (hfun (a / v) (w1 * Real.exp (-a ^ 2 / (2 * v)) / w0) x) := by
  funext x
  have hc : 0 < w1 * Real.exp (-a ^ 2 / (2 * v)) / w0 := by positivity
  have hs : 0 < Real.sqrt (2 * Real.pi * v) := by
    apply Real.sqrt_pos.2
    have : (0 : ℝ) < v := lt_of_le_of_ne v.2 (Ne.symm hv)
    positivity
  rw [mix_eq w0 w1 a v hv hw0.ne', Real.log_mul (by positivity) (hfun_pos _ _ _ hc).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem curv_mix (w0 w1 a : ℝ) (v : NNReal) (hv : (v : ℝ) ≠ 0) (hw0 : 0 < w0) (hw1 : 0 < w1)
    (x u : ℝ) :
    OMA.S_mo_422484.curvature (mix w0 w1 a v) x u =
      -(u * u * D2 v (a / v) (w1 * Real.exp (-a ^ 2 / (2 * v)) / w0) x) := by
  have hc : 0 < w1 * Real.exp (-a ^ 2 / (2 * v)) / w0 := by positivity
  unfold OMA.S_mo_422484.curvature
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, log_mix w0 w1 a v hv hw0 hw1]
  have hd1 : deriv (fun x => Real.log (w0 * (Real.sqrt (2 * Real.pi * v))⁻¹) - x ^ 2 / (2 * v) +
        Real.log (hfun (a / v) (w1 * Real.exp (-a ^ 2 / (2 * v)) / w0) x)) =
      D1 v (a / v) (w1 * Real.exp (-a ^ 2 / (2 * v)) / w0) := by
    funext y
    exact (hasDeriv_f _ v _ _ y hv hc).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, (hasDeriv_D1 v _ _ x hv hc).deriv]
  simp [Fin.prod_univ_two]
  left
  ring

noncomputable def gmix (w0 w1 a : ℝ) (v : NNReal) : Measure ℝ :=
  ENNReal.ofReal w0 • gaussianReal 0 v + ENNReal.ofReal w1 • gaussianReal a v +
    ENNReal.ofReal w1 • gaussianReal (-a) v

theorem density_mix (w0 w1 a : ℝ) (v : NNReal) (hv : v ≠ 0) (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) :
    OMA.S_mo_422484.density volume (mix w0 w1 a v) = gmix w0 w1 a v := by
  unfold OMA.S_mo_422484.density gmix
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    gaussianReal_of_var_ne_zero _ hv]
  have hf : (fun x => ENNReal.ofReal (mix w0 w1 a v x)) =
      (ENNReal.ofReal w0 • gaussianPDF 0 v + ENNReal.ofReal w1 • gaussianPDF a v) +
        ENNReal.ofReal w1 • gaussianPDF (-a) v := by
    funext x
    have g0 := (gaussianPDFReal_pos 0 v x hv).le
    have g1 := (gaussianPDFReal_pos a v x hv).le
    have g2 := (gaussianPDFReal_pos (-a) v x hv).le
    simp only [mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul, gaussianPDF]
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hw0, ENNReal.ofReal_mul hw1, ENNReal.ofReal_mul hw1]
  rw [hf, withDensity_add_left (((measurable_gaussianPDF _ _).const_smul _).add
      ((measurable_gaussianPDF _ _).const_smul _)),
    withDensity_add_left ((measurable_gaussianPDF _ _).const_smul _),
    withDensity_smul _ (measurable_gaussianPDF _ _), withDensity_smul _ (measurable_gaussianPDF _ _),
    withDensity_smul _ (measurable_gaussianPDF _ _)]

theorem gmix_conv (w0 w1 a : ℝ) (v t : NNReal) :
    gmix w0 w1 a v ∗ gaussianReal 0 t = gmix w0 w1 a (v + t) := by
  unfold gmix
  rw [Measure.add_conv, Measure.add_conv, Measure.conv_smul_left, Measure.conv_smul_left,
    Measure.conv_smul_left, gaussianReal_conv_gaussianReal, gaussianReal_conv_gaussianReal,
    gaussianReal_conv_gaussianReal]
  simp

theorem gmix_prob (w0 w1 a : ℝ) (v : NNReal) (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1)
    (hsum : w0 + 2 * w1 = 1) : IsProbabilityMeasure (gmix w0 w1 a v) := by
  constructor
  unfold gmix
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hw0 hw1, ← ENNReal.ofReal_add (by positivity) hw1]
  rw [show w0 + w1 + w1 = 1 by linarith]
  simp

theorem mix_pos (w0 w1 a : ℝ) (v : NNReal) (hv : v ≠ 0) (hw0 : 0 < w0) (hw1 : 0 < w1) (x : ℝ) :
    0 < mix w0 w1 a v x := by
  have g0 := gaussianPDFReal_pos 0 v x hv
  have g1 := gaussianPDFReal_pos a v x hv
  have g2 := gaussianPDFReal_pos (-a) v x hv
  unfold mix
  positivity

theorem mix_contDiff (w0 w1 a : ℝ) (v : NNReal) : ContDiff ℝ 2 (mix w0 w1 a v) := by
  unfold mix gaussianPDFReal
  fun_prop

theorem bound_p (x : ℝ) : -2731 / 341 ≤ -D2 1 6 (1 / 64) x := by
  unfold D2 hfun
  have hS : 0 ≤ Real.exp (6 * x) + Real.exp (-(6 * x)) := by positivity
  set S := Real.exp (6 * x) + Real.exp (-(6 * x))
  have hh : 0 < (1 + 1 / 64 * S) ^ 2 := by positivity
  have : 6 ^ 2 * (1 / 64 * S + 4 * (1 / 64) ^ 2) / (1 + 1 / 64 * S) ^ 2 ≤ 3072 / 341 := by
    rw [div_le_iff₀ hh]
    nlinarith [sq_nonneg (1 / 64 * S - (1 - 1 / 512))]
  linarith

theorem neg_p : -D2 1 6 (1 / 64) 0 < 0 := by
  unfold D2 hfun
  norm_num

theorem q_val (c : ℝ) (hc : 9 ≤ c) : -D2 2 3 c 0 < -2731 / 341 := by
  unfold D2 hfun
  simp only [mul_zero, neg_zero, Real.exp_zero]
  have h1 : (0 : ℝ) < 1 + c * (1 + 1) := by linarith
  have : 3 ^ 2 * (c * (1 + 1) + 4 * c ^ 2) / (1 + c * (1 + 1)) ^ 2 = 18 * c / (1 + 2 * c) := by
    field_simp
    ring
  rw [this]
  have h2 : 5803 / 682 < 18 * c / (1 + 2 * c) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  linarith

theorem exp9 : (576 : ℝ) ≤ Real.exp 9 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : Real.exp 9 = Real.exp 1 ^ 9 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  have h3 : (2.7 : ℝ) ^ 9 ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) h1.le 9
  have h4 : (576 : ℝ) ≤ 2.7 ^ 9 := by norm_num
  linarith

end OMA.X_mo_422484

open MeasureTheory ProbabilityTheory OMA.X_mo_422484 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422484.main) := by
  intro h
  set w0 : ℝ := 1 / (1 + Real.exp 18 / 32) with hw0def
  set w1 : ℝ := w0 * Real.exp 18 / 64 with hw1def
  have hw0 : 0 < w0 := by positivity
  have hw1 : 0 < w1 := by positivity
  have hsum : w0 + 2 * w1 = 1 := by
    rw [hw1def, hw0def]
    field_simp
    ring
  set L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (-2731 / 341 : ℝ) • ContinuousLinearMap.mul ℝ ℝ with hLdef
  have hL : ∀ u v, L u v = -2731 / 341 * (u * v) := fun u v => by simp [hLdef]
  have h1 : ((1 : NNReal) : ℝ) ≠ 0 := by norm_num
  have h2 : ((2 : NNReal) : ℝ) ≠ 0 := by norm_num
  have hcp : w1 * Real.exp (-6 ^ 2 / (2 * ((1 : NNReal) : ℝ))) / w0 = 1 / 64 := by
    rw [hw1def]
    have : Real.exp 18 * Real.exp (-6 ^ 2 / (2 * ((1 : NNReal) : ℝ))) = 1 := by
      rw [← Real.exp_add]; norm_num
    rw [div_eq_iff hw0.ne']
    linear_combination (w0 / 64) * this
  have hcq : w1 * Real.exp (-6 ^ 2 / (2 * ((2 : NNReal) : ℝ))) / w0 = Real.exp 9 / 64 := by
    rw [hw1def]
    have : Real.exp 18 * Real.exp (-6 ^ 2 / (2 * ((2 : NNReal) : ℝ))) = Real.exp 9 := by
      rw [← Real.exp_add]; norm_num
    rw [div_eq_iff hw0.ne']
    linear_combination (w0 / 64) * this
  have hb1 : (6 : ℝ) / ((1 : NNReal) : ℝ) = 6 := by norm_num
  have hb2 : (6 : ℝ) / ((2 : NNReal) : ℝ) = 3 := by norm_num
  have hv1 : (((1 : NNReal) : ℝ)) = 1 := by norm_num
  have hv2 : (((2 : NNReal) : ℝ)) = 2 := by norm_num
  have hcurvp : ∀ x u, OMA.S_mo_422484.curvature (mix w0 w1 6 1) x u =
      -(u * u * D2 1 6 (1 / 64) x) := by
    intro x u
    rw [curv_mix w0 w1 6 1 h1 hw0 hw1, hcp, hb1, hv1]
  have hcurvq : ∀ x u, OMA.S_mo_422484.curvature (mix w0 w1 6 2) x u =
      -(u * u * D2 2 3 (Real.exp 9 / 64) x) := by
    intro x u
    rw [curv_mix w0 w1 6 2 h2 hw0 hw1, hcq, hb2, hv2]
  have key := h ℝ volume (gaussianReal 0 1) (mix w0 w1 6 1) (mix w0 w1 6 2) L inferInstance
    inferInstance integral_id_gaussianReal
    (by
      intro u hu
      rw [covarianceBilin_real_self, variance_id_gaussianReal]
      have := pow_pos (abs_pos.2 hu) 2
      rw [sq_abs] at this
      simpa using this)
    (fun u v => by rw [hL, hL, mul_comm u v])
    ⟨1, by rw [hL]; norm_num⟩
    (mix_contDiff _ _ _ _) (mix_pos _ _ _ _ one_ne_zero hw0 hw1)
    (by rw [density_mix _ _ _ _ one_ne_zero hw0.le hw1.le]; exact gmix_prob _ _ _ _ hw0.le hw1.le hsum)
    ⟨0, 1, by rw [hcurvp]; have := neg_p; linarith⟩
    (by
      intro x u
      rw [hL, hcurvp]
      have hb := bound_p x
      have hu : 0 ≤ u * u := mul_self_nonneg u
      nlinarith)
    (mix_contDiff _ _ _ _) (mix_pos _ _ _ _ two_ne_zero hw0 hw1)
    (by
      rw [density_mix _ _ _ _ two_ne_zero hw0.le hw1.le,
        density_mix _ _ _ _ one_ne_zero hw0.le hw1.le, gmix_conv]
      norm_num)
    0 1
  rw [hL, hcurvq] at key
  have hq := q_val (Real.exp 9 / 64) (by have := exp9; linarith)
  linarith

