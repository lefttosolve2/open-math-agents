import OMAStatements.S_mo_98263
import Mathlib

open MeasureTheory Filter Topology
open scoped FourierTransform

private lemma norm_exp_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have hfac : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) *
        (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set θ : ℝ := a - b
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hre : (Complex.exp ((θ : ℂ) * Complex.I) - 1).re = Real.cos θ - 1 := by
      rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]
    have him : (Complex.exp ((θ : ℂ) * Complex.I) - 1).im = Real.sin θ := by
      rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    rw [Complex.normSq_apply, hre, him]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h1 := Real.cos_two_mul' (θ / 2)
      have h2 := Real.cos_sq_add_sin_sq (θ / 2)
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h1
      linarith
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      nlinarith [sq_abs (Real.sin (θ / 2)), sq_abs (θ / 2), abs_nonneg (Real.sin (θ / 2)),
        abs_nonneg (θ / 2)]
    rw [sq_abs]
    nlinarith
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]

private lemma tendsto_zero_of_integrable_of_tendsto_atTop {g : ℝ → ℂ} {L : ℂ}
    (hg : Integrable g) (ht : Tendsto g atTop (𝓝 L)) : L = 0 := by
  by_contra hL
  have hpos : 0 < ‖L‖ / 2 := half_pos (norm_pos_iff.mpr hL)
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨X, hX⟩ := ht (‖L‖ / 2) hpos
  let M : ℝ := (∫ x : ℝ, ‖g x‖) / (‖L‖ / 2) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ ∫ x : ℝ, ‖g x‖ := integral_nonneg fun _ => norm_nonneg _
    dsimp [M]
    positivity
  have h1 : M * (‖L‖ / 2) ≤ ∫ x in Set.Icc X (X + M), ‖g x‖ := by
    have hconst : ∫ _x in Set.Icc X (X + M), (‖L‖ / 2) = M * (‖L‖ / 2) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc]
      have hsub : X + M - X = M := by ring
      rw [hsub, ENNReal.toReal_ofReal hM_pos.le, smul_eq_mul]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hg.norm.integrableOn measurableSet_Icc ?_
    intro x hx
    have hdist : ‖g x - L‖ < ‖L‖ / 2 := by simpa [dist_eq_norm] using hX x hx.1
    have htri : ‖L‖ - ‖g x‖ ≤ ‖g x - L‖ := by
      have := norm_sub_norm_le L (g x)
      rwa [norm_sub_rev] at this
    linarith
  have h2 : ∫ x in Set.Icc X (X + M), ‖g x‖ ≤ ∫ x : ℝ, ‖g x‖ :=
    setIntegral_le_integral hg.norm (Eventually.of_forall fun _ => norm_nonneg _)
  have h3 : M * (‖L‖ / 2) = (∫ x : ℝ, ‖g x‖) + ‖L‖ / 2 := by
    dsimp [M]
    field_simp [hpos.ne']
  linarith

private lemma tendsto_zero_of_integrable_of_tendsto_atBot {g : ℝ → ℂ} {L : ℂ}
    (hg : Integrable g) (ht : Tendsto g atBot (𝓝 L)) : L = 0 := by
  have hg' : Integrable (fun x : ℝ => g (-x)) := hg.comp_neg
  have ht' : Tendsto (fun x : ℝ => g (-x)) atTop (𝓝 L) := ht.comp tendsto_neg_atTop_atBot
  exact tendsto_zero_of_integrable_of_tendsto_atTop hg' ht'

private lemma integral_deriv_eq_zero_of_integrable {g : ℝ → ℂ}
    (hg : Integrable g) (hdiff : Differentiable ℝ g) (hdg : Integrable (deriv g)) :
    ∫ x : ℝ, deriv g x = 0 := by
  have hIoi : Tendsto (fun b : ℝ => ∫ x in (0 : ℝ)..b, deriv g x) atTop
      (𝓝 (∫ x in Set.Ioi (0 : ℝ), deriv g x)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hdg.integrableOn tendsto_id
  have hIic : Tendsto (fun a : ℝ => ∫ x in a..(0 : ℝ), deriv g x) atBot
      (𝓝 (∫ x in Set.Iic (0 : ℝ), deriv g x)) :=
    intervalIntegral_tendsto_integral_Iic 0 hdg.integrableOn tendsto_id
  have htop_lim : Tendsto g atTop (𝓝 (g 0 + ∫ x in Set.Ioi (0 : ℝ), deriv g x)) := by
    refine (tendsto_const_nhds.add hIoi).congr fun b => ?_
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := b)
      (fun x _ => (hdiff x).hasDerivAt) hdg.intervalIntegrable
    rw [hftc]
    ring
  have hbot_lim : Tendsto g atBot (𝓝 (g 0 - ∫ x in Set.Iic (0 : ℝ), deriv g x)) := by
    refine (tendsto_const_nhds.sub hIic).congr fun a => ?_
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := (0 : ℝ))
      (fun x _ => (hdiff x).hasDerivAt) hdg.intervalIntegrable
    rw [hftc]
    ring
  have hLtop : g 0 + ∫ x in Set.Ioi (0 : ℝ), deriv g x = 0 :=
    tendsto_zero_of_integrable_of_tendsto_atTop hg htop_lim
  have hLbot : g 0 - ∫ x in Set.Iic (0 : ℝ), deriv g x = 0 :=
    tendsto_zero_of_integrable_of_tendsto_atBot hg hbot_lim
  rw [hLtop] at htop_lim
  rw [hLbot] at hbot_lim
  have h1 : Tendsto (fun n : ℕ => ∫ x in (-(n : ℝ))..(n : ℝ), deriv g x) atTop
      (𝓝 (∫ x : ℝ, deriv g x)) :=
    intervalIntegral_tendsto_integral hdg
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => ∫ x in (-(n : ℝ))..(n : ℝ), deriv g x) atTop (𝓝 0) := by
    have hEq : (fun n : ℕ => ∫ x in (-(n : ℝ))..(n : ℝ), deriv g x) =
        fun n : ℕ => g (n : ℝ) - g (-(n : ℝ)) := by
      ext n
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => (hdiff x).hasDerivAt) hdg.intervalIntegrable
    rw [hEq]
    simpa using (htop_lim.comp tendsto_natCast_atTop_atTop).sub
      (hbot_lim.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  exact tendsto_nhds_unique h1 h2

theorem OMA.solution : type_of% @OMA.S_mo_98263.main := by
  intro f hf hdiff hdf hxf R δ M samples hR hnet hsamples y
  have hF_eq : ∀ w : ℝ,
      𝓕 f w = ∫ x : ℝ, Complex.exp (((-2 * Real.pi * x * w : ℝ) : ℂ) * Complex.I) * f x := by
    intro w
    change ∫ x : ℝ, Real.fourierChar (-inner ℝ x w) • f x = _
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    change Complex.exp (((2 * Real.pi * -(w * x) : ℝ) : ℂ) * Complex.I) * f x = _
    congr 2
    push_cast
    ring
  have hexp_int : ∀ (h : ℝ → ℂ) (w : ℝ), Integrable h →
      Integrable (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * w : ℝ) : ℂ) * Complex.I) * h x) := by
    intro h w hh
    have hcont : Continuous (fun x : ℝ =>
        Complex.exp (((-2 * Real.pi * x * w : ℝ) : ℂ) * Complex.I)) := by
      fun_prop
    refine hh.norm.mono' (hcont.aestronglyMeasurable.mul hh.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  by_cases hy : |y| ≤ R
  · refine le_trans ?_ (le_max_left _ _)
    obtain ⟨s, hs_mem, hys⟩ := hnet y hy
    have hM : ‖𝓕 f s‖ ≤ M := hsamples s hs_mem
    have hsub : 𝓕 f y - 𝓕 f s = ∫ x : ℝ,
        (Complex.exp (((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I) -
         Complex.exp (((-2 * Real.pi * x * s : ℝ) : ℂ) * Complex.I)) * f x := by
      rw [hF_eq y, hF_eq s, ← integral_sub (hexp_int f y hf) (hexp_int f s hf)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      ring
    have hdiff_le : ‖𝓕 f y - 𝓕 f s‖ ≤ (2 * Real.pi * ∫ x : ℝ, ‖x • f x‖) * δ := by
      rw [hsub]
      calc ‖∫ x : ℝ, (Complex.exp (((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((-2 * Real.pi * x * s : ℝ) : ℂ) * Complex.I)) * f x‖
          ≤ ∫ x : ℝ, ‖(Complex.exp (((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((-2 * Real.pi * x * s : ℝ) : ℂ) * Complex.I)) * f x‖ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ x : ℝ, (2 * Real.pi * δ) * ‖x • f x‖ := by
              refine integral_mono ?_ (hxf.norm.const_mul (2 * Real.pi * δ)) ?_
              · have hi := (hexp_int f y hf).sub (hexp_int f s hf)
                simpa [sub_mul] using hi.norm
              · intro x
                dsimp only
                rw [norm_mul, norm_smul, Real.norm_eq_abs]
                have h1 := norm_exp_I_sub_le (-2 * Real.pi * x * y) (-2 * Real.pi * x * s)
                have h2 : |-2 * Real.pi * x * y - -2 * Real.pi * x * s| =
                    2 * Real.pi * |y - s| * |x| := by
                  have : -2 * Real.pi * x * y - -2 * Real.pi * x * s =
                      -(2 * Real.pi) * (y - s) * x := by ring
                  rw [this, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity)]
                rw [h2] at h1
                have h3 : 2 * Real.pi * |y - s| * |x| ≤ 2 * Real.pi * δ * |x| :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hys (by positivity)) (abs_nonneg x)
                calc ‖Complex.exp (((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I) -
                        Complex.exp (((-2 * Real.pi * x * s : ℝ) : ℂ) * Complex.I)‖ * ‖f x‖
                    ≤ (2 * Real.pi * δ * |x|) * ‖f x‖ :=
                        mul_le_mul_of_nonneg_right (le_trans h1 h3) (norm_nonneg _)
                  _ = 2 * Real.pi * δ * (|x| * ‖f x‖) := by ring
        _ = (2 * Real.pi * δ) * ∫ x : ℝ, ‖x • f x‖ := integral_const_mul _ _
        _ = (2 * Real.pi * ∫ x : ℝ, ‖x • f x‖) * δ := by ring
    calc ‖𝓕 f y‖ = ‖𝓕 f s + (𝓕 f y - 𝓕 f s)‖ := by ring_nf
      _ ≤ ‖𝓕 f s‖ + ‖𝓕 f y - 𝓕 f s‖ := norm_add_le _ _
      _ ≤ M + (2 * Real.pi * ∫ x : ℝ, ‖x • f x‖) * δ := add_le_add hM hdiff_le
  · refine le_trans ?_ (le_max_right _ _)
    push Not at hy
    let g : ℝ → ℂ := fun x => Complex.exp (((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I) * f x
    have hg_deriv : ∀ x : ℝ, HasDerivAt g
        ((((-2 * Real.pi * y : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I) * f x) +
         Complex.exp (((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I) * deriv f x) x := by
      intro x
      have hlin : HasDerivAt (fun t : ℝ => (((-2 * Real.pi * t * y : ℝ) : ℂ) * Complex.I))
          ((((-2 * Real.pi * y : ℝ) : ℂ) * Complex.I)) x := by
        have h1 : HasDerivAt (fun t : ℝ => (((-2 * Real.pi : ℝ) : ℂ) * (t : ℂ)) * ((y : ℂ) * Complex.I))
            ((((-2 * Real.pi : ℝ) : ℂ) * (1 : ℂ)) * ((y : ℂ) * Complex.I)) x :=
          ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul ((-2 * Real.pi : ℝ) : ℂ)).mul_const
            ((y : ℂ) * Complex.I)
        have hfun : (fun t : ℝ => (((-2 * Real.pi * t * y : ℝ) : ℂ) * Complex.I)) =
            fun t : ℝ => (((-2 * Real.pi : ℝ) : ℂ) * (t : ℂ)) * ((y : ℂ) * Complex.I) := by
          ext t; push_cast; ring
        have hval : ((((-2 * Real.pi : ℝ) : ℂ) * (1 : ℂ)) * ((y : ℂ) * Complex.I)) =
            ((((-2 * Real.pi * y : ℝ) : ℂ) * Complex.I)) := by push_cast; ring
        rw [hfun, ← hval]
        exact h1
      have hexp : HasDerivAt (fun t : ℝ => Complex.exp (((-2 * Real.pi * t * y : ℝ) : ℂ) * Complex.I))
          (Complex.exp (((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I) *
            ((((-2 * Real.pi * y : ℝ) : ℂ) * Complex.I))) x := hlin.cexp
      have hprod := hexp.mul (hdiff x).hasDerivAt
      have hval2 :
          (Complex.exp (((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I) *
            ((((-2 * Real.pi * y : ℝ) : ℂ) * Complex.I))) * f x +
          Complex.exp (((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I) * deriv f x =
          ((((-2 * Real.pi * y : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I) * f x) +
          Complex.exp (((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I) * deriv f x) := by ring
      rw [← hval2]
      exact hprod
    have hg_diff : Differentiable ℝ g := fun x => (hg_deriv x).differentiableAt
    have hderiv_eq : deriv g = fun x : ℝ =>
        ((((-2 * Real.pi * y : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I) * f x) +
         Complex.exp (((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I) * deriv f x) := by
      ext x
      exact (hg_deriv x).deriv
    have hterm1 : Integrable (fun x : ℝ =>
        ((((-2 * Real.pi * y : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I) * f x))) :=
      (hexp_int f y hf).const_mul _
    have hterm2 : Integrable (fun x : ℝ =>
        Complex.exp (((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I) * deriv f x) :=
      hexp_int (deriv f) y hdf
    have hdg : Integrable (deriv g) := by
      rw [hderiv_eq]
      exact hterm1.add hterm2
    have hint0 : ∫ x : ℝ, deriv g x = 0 :=
      integral_deriv_eq_zero_of_integrable (hexp_int f y hf) hg_diff hdg
    rw [hderiv_eq, integral_add hterm1 hterm2, integral_const_mul, ← hF_eq y] at hint0
    have heq : (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) * 𝓕 f y =
        ∫ x : ℝ, Complex.exp (((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I) * deriv f x := by
      have hneg : (((-2 * Real.pi * y : ℝ) : ℂ) * Complex.I) =
          -((((2 * Real.pi * y : ℝ) : ℂ) * Complex.I)) := by push_cast; ring
      rw [hneg] at hint0
      linear_combination -hint0
    have hnorm_lhs : ‖(((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) * 𝓕 f y‖ =
        (2 * Real.pi * |y|) * ‖𝓕 f y‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        abs_mul, abs_of_pos (by positivity)]
    have hnorm_rhs : ‖∫ x : ℝ, Complex.exp (((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I) *
        deriv f x‖ ≤ ∫ x : ℝ, ‖deriv f x‖ := by
      calc ‖∫ x : ℝ, Complex.exp (((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I) * deriv f x‖
          ≤ ∫ x : ℝ, ‖Complex.exp (((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I) * deriv f x‖ :=
              norm_integral_le_integral_norm _
        _ = ∫ x : ℝ, ‖deriv f x‖ := by
              refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              dsimp only
              rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hmul_le : (2 * Real.pi * R) * ‖𝓕 f y‖ ≤ ∫ x : ℝ, ‖deriv f x‖ := by
      calc (2 * Real.pi * R) * ‖𝓕 f y‖
          ≤ (2 * Real.pi * |y|) * ‖𝓕 f y‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy.le (by positivity))
                (norm_nonneg _)
        _ = ‖(((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) * 𝓕 f y‖ := hnorm_lhs.symm
        _ = ‖∫ x : ℝ, Complex.exp (((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I) * deriv f x‖ :=
              congrArg norm heq
        _ ≤ ∫ x : ℝ, ‖deriv f x‖ := hnorm_rhs
    exact (le_div_iff₀ (by positivity : 0 < 2 * Real.pi * R)).mpr (by linarith)
