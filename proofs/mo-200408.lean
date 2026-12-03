import OMAStatements.S_mo_200408

namespace OMA.X_mo_200408

open OMA.S_mo_200408 Complex Polynomial MeasureTheory Finset
open scoped BigOperators Interval ComplexConjugate

noncomputable def period : ℝ := 2 * Real.pi

lemma period_pos : 0 < period := by unfold period; positivity

noncomputable def meanAxis (a b : ℝ) : ℝ := (a + b) / 2
noncomputable def ratio (a b : ℝ) : ℝ := (a - b) / (a + b)

lemma meanAxis_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < meanAxis a b := by
  unfold meanAxis
  positivity

lemma ratio_lt_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : |ratio a b| < 1 := by
  unfold ratio
  rw [abs_div, abs_of_pos (add_pos ha hb), div_lt_one (add_pos ha hb), abs_lt]
  constructor <;> linarith

lemma ratio_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) : ratio a b ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr hne) (add_pos ha hb).ne'

lemma axis_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a = meanAxis a b * (1 + ratio a b) := by
  unfold meanAxis ratio
  field_simp [(add_pos ha hb).ne']
  ring

lemma axis_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b = meanAxis a b * (1 - ratio a b) := by
  unfold meanAxis ratio
  field_simp [(add_pos ha hb).ne']
  ring

noncomputable def q (r t : ℝ) : ℝ := 1 + r ^ 2 - 2 * r * Real.cos (2 * t)
noncomputable def wt (r t : ℝ) : ℝ := Real.sqrt (q r t)

lemma q_pos {r : ℝ} (hr : |r| < 1) (t : ℝ) : 0 < q r t := by
  have hp : r * Real.cos (2 * t) ≤ |r| := by
    calc
      _ ≤ |r * Real.cos (2 * t)| := le_abs_self _
      _ = |r| * |Real.cos (2 * t)| := abs_mul _ _
      _ ≤ |r| := mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hsq : 0 < (1 - |r|) ^ 2 := pow_pos (sub_pos.mpr hr) _
  have ha : |r| ^ 2 = r ^ 2 := sq_abs _
  unfold q
  nlinarith only [hp, hsq, ha]

lemma wt_pos {r : ℝ} (hr : |r| < 1) (t : ℝ) : 0 < wt r t :=
  Real.sqrt_pos.mpr (q_pos hr t)

lemma wt_sq {r : ℝ} (hr : |r| < 1) (t : ℝ) : wt r t ^ 2 = q r t :=
  Real.sq_sqrt (q_pos hr t).le

lemma wt_continuous (r : ℝ) : Continuous (wt r) := by
  unfold wt q
  fun_prop

lemma ellipse_deriv (z₀ u : ℂ) (a b t : ℝ) : deriv (ellipsePath z₀ u a b) t =
    u * ((↑(-a * Real.sin t) : ℂ) + (↑(b * Real.cos t) : ℂ) * I) := by
  have h₁ := ((Real.hasDerivAt_cos t).const_mul a).ofReal_comp
  have h₂ := ((Real.hasDerivAt_sin t).const_mul b).ofReal_comp.mul_const I
  have h := ((h₁.add h₂).const_mul u).const_add z₀
  change HasDerivAt (ellipsePath z₀ u a b)
    (u * ((↑(a * -Real.sin t) : ℂ) + (↑(b * Real.cos t) : ℂ) * I)) t at h
  simpa only [mul_neg, neg_mul] using h.deriv

lemma speed (z₀ u : ℂ) {a b : ℝ} (hu : ‖u‖ = 1) (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    ‖deriv (ellipsePath z₀ u a b) t‖ = meanAxis a b * wt (ratio a b) t := by
  let A := meanAxis a b
  let r := ratio a b
  rw [ellipse_deriv, norm_mul, hu, one_mul]
  change ‖(↑(-a * Real.sin t) : ℂ) + (↑(b * Real.cos t) : ℂ) * I‖ = A * wt r t
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (meanAxis_pos ha hb).le (Real.sqrt_nonneg _))).mp
  rw [Complex.sq_norm, Complex.normSq_apply, mul_pow]
  change _ = A ^ 2 * (wt r t) ^ 2
  rw [wt_sq (ratio_lt_one ha hb)]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
    mul_zero, sub_zero, add_zero, zero_add, mul_one, q, Real.cos_two_mul']
  change (-a * Real.sin t) * (-a * Real.sin t) + b * Real.cos t * (b * Real.cos t) =
    A ^ 2 * (1 + r ^ 2 - 2 * r * (Real.cos t ^ 2 - Real.sin t ^ 2))
  have h₁ : a = A * (1 + r) := axis_left ha hb
  have h₂ : b = A * (1 - r) := axis_right ha hb
  rw [h₁, h₂]
  have h := Real.sin_sq_add_cos_sq t
  nlinarith only [congrArg (fun z : ℝ => A ^ 2 * (1 + r ^ 2) * z) h]

noncomputable def freq (n : ℕ) (t : ℝ) : ℝ := 2 * (n : ℝ) * t

noncomputable def moment (r : ℝ) (n : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..period, Real.cos (freq n t) * wt r t

lemma moment_integrable (r : ℝ) (n : ℕ) :
    IntervalIntegrable (fun t => Real.cos (freq n t) * wt r t) volume 0 period := by
  have hf : Continuous (fun t => Real.cos (freq n t)) := by unfold freq; fun_prop
  exact (hf.mul (wt_continuous r)).intervalIntegrable _ _

lemma moment_zero_pos {r : ℝ} (hr : |r| < 1) : 0 < moment r 0 := by
  have hm : moment r 0 = ∫ t in (0 : ℝ)..period, wt r t := by simp [moment, freq]
  rw [hm]
  apply intervalIntegral.integral_pos period_pos (wt_continuous r).continuousOn
  · exact fun x _ => (wt_pos hr x).le
  · exact ⟨0, ⟨le_rfl, period_pos.le⟩, wt_pos hr 0⟩

lemma q_deriv (r t : ℝ) : HasDerivAt (q r) (4 * r * Real.sin (2 * t)) t := by
  have h₁ : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have h₂ := ((Real.hasDerivAt_cos (2 * t)).comp t h₁).const_mul (2 * r)
  have h := h₂.const_sub (1 + r ^ 2)
  change HasDerivAt (q r) (-(2 * r * (-Real.sin (2 * t) * 2))) t at h
  rw [show -(2 * r * (-Real.sin (2 * t) * 2)) = 4 * r * Real.sin (2 * t) by ring] at h
  exact h

lemma wt_deriv {r : ℝ} (hr : |r| < 1) (t : ℝ) :
    HasDerivAt (wt r) (2 * r * Real.sin (2 * t) / wt r t) t := by
  have h := (q_deriv r t).sqrt (q_pos hr t).ne'
  change HasDerivAt (wt r) ((4 * r * Real.sin (2 * t)) / (2 * wt r t)) t at h
  have he : (4 * r * Real.sin (2 * t)) / (2 * wt r t) =
      2 * r * Real.sin (2 * t) / wt r t := by ring
  rwa [he] at h

lemma sin_freq_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x => Real.sin (freq n x)) ((2 * (n : ℝ)) * Real.cos (freq n t)) t := by
  have h : HasDerivAt (freq n) (2 * (n : ℝ)) t := by
    unfold freq
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (2 * (n : ℝ))
  have h₁ := (Real.hasDerivAt_sin (freq n t)).comp t h
  change HasDerivAt (fun x => Real.sin (freq n x)) (Real.cos (freq n t) * (2 * (n : ℝ))) t at h₁
  rwa [mul_comm (Real.cos (freq n t))] at h₁

lemma momentum_deriv {r : ℝ} (hr : |r| < 1) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun t => q r t * wt r t * Real.sin (freq n t))
      ((6 * r * Real.sin (2 * t) * Real.sin (freq n t) +
        (2 * (n : ℝ)) * q r t * Real.cos (freq n t)) * wt r t) t := by
  have h := ((q_deriv r t).mul (wt_deriv hr t)).mul (sin_freq_deriv n t)
  have hq : q r t * (2 * r * Real.sin (2 * t) / wt r t) =
      2 * r * Real.sin (2 * t) * wt r t := by
    rw [← wt_sq hr t]
    field_simp [(wt_pos hr t).ne']
  change HasDerivAt (fun t => q r t * wt r t * Real.sin (freq n t))
    ((4 * r * Real.sin (2 * t) * wt r t + q r t * (2 * r * Real.sin (2 * t) / wt r t)) *
      Real.sin (freq n t) + q r t * wt r t * (2 * (n : ℝ) * Real.cos (freq n t))) t at h
  rw [hq] at h
  have hcoef : ((4 * r * Real.sin (2 * t) * wt r t + 2 * r * Real.sin (2 * t) * wt r t) *
      Real.sin (freq n t) + q r t * wt r t * (2 * (n : ℝ) * Real.cos (freq n t))) =
      (6 * r * Real.sin (2 * t) * Real.sin (freq n t) +
        (2 * (n : ℝ)) * q r t * Real.cos (freq n t)) * wt r t := by ring
  rwa [hcoef] at h

lemma integrand_recurrence (r : ℝ) (n : ℕ) (t : ℝ) :
    (6 * r * Real.sin (2 * t) * Real.sin (freq (n + 1) t) +
      (2 * (↑(n + 1) : ℝ)) * q r t * Real.cos (freq (n + 1) t)) * wt r t =
      (2 * (n + 1) * (1 + r ^ 2)) * (Real.cos (freq (n + 1) t) * wt r t) +
      ((1 - 2 * n) * r) * (Real.cos (freq n t) * wt r t) -
      ((2 * n + 5) * r) * (Real.cos (freq (n + 2) t) * wt r t) := by
  have h₁ : freq (n + 1) t - 2 * t = freq n t := by unfold freq; push_cast; ring
  have h₂ : freq (n + 1) t + 2 * t = freq (n + 2) t := by unfold freq; push_cast; ring
  have hs := Real.two_mul_sin_mul_sin (freq (n + 1) t) (2 * t)
  have hc := Real.two_mul_cos_mul_cos (freq (n + 1) t) (2 * t)
  rw [h₁, h₂] at hs hc
  unfold q
  push_cast
  nlinarith only [congrArg (fun x : ℝ => 3 * r * wt r t * x) hs,
    congrArg (fun x : ℝ => 2 * ((n : ℝ) + 1) * r * wt r t * x) hc]

lemma moment_recurrence {r : ℝ} (hr : |r| < 1) (n : ℕ) :
    ((2 * n + 5) * r) * moment r (n + 2) -
      (2 * (n + 1) * (1 + r ^ 2)) * moment r (n + 1) +
      ((2 * n - 1) * r) * moment r n = 0 := by
  let f : ℕ → ℝ → ℝ := fun k t => Real.cos (freq k t) * wt r t
  let A : ℝ := 2 * (n + 1) * (1 + r ^ 2)
  let B : ℝ := (1 - 2 * n) * r
  let C : ℝ := (2 * n + 5) * r
  have hd (t : ℝ) : HasDerivAt (fun t => q r t * wt r t * Real.sin (freq (n + 1) t))
      (A * f (n + 1) t + B * f n t - C * f (n + 2) t) t :=
    (integrand_recurrence r n t) ▸ momentum_deriv hr (n + 1) t
  have hfi (k : ℕ) : IntervalIntegrable (f k) volume 0 period := moment_integrable r k
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (((hfi (n + 1)).const_mul A).add ((hfi n).const_mul B) |>.sub ((hfi (n + 2)).const_mul C))
  have hsin : Real.sin (freq (n + 1) period) = 0 := by
    have h : freq (n + 1) period = ((2 * (n + 1) : ℕ) : ℝ) * (2 * Real.pi) := by
      unfold freq period
      push_cast
      ring
    rw [h]
    simpa using Real.sin_add_nat_mul_two_pi 0 (2 * (n + 1))
  have hz : Real.sin (freq (n + 1) 0) = 0 := by simp [freq]
  rw [hsin, hz, mul_zero, mul_zero, sub_zero] at hint
  rw [intervalIntegral.integral_sub (((hfi _).const_mul _).add ((hfi _).const_mul _))
    ((hfi _).const_mul _), intervalIntegral.integral_add ((hfi _).const_mul _) ((hfi _).const_mul _)]
    at hint
  simp only [intervalIntegral.integral_const_mul] at hint
  change A * moment r (n + 1) + B * moment r n - C * moment r (n + 2) = 0 at hint
  unfold A B C at hint
  linarith only [hint]


/-- The two powers are a polynomial of the sum when the product is fixed. -/
noncomputable def faber (r : ℂ) : ℕ → ℂ[X]
  | 0 => C 2
  | 1 => X
  | n + 2 => X * faber r (n + 1) - C r * faber r n

lemma faber_eval (x y r : ℂ) (hr : x * y = r) (n : ℕ) :
    (faber r n).eval (x + y) = x ^ n + y ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [faber]; norm_num
  | one => simp [faber]
  | more n h₀ h₁ =>
    rw [faber, eval_sub, eval_mul, eval_mul, eval_X, eval_C, h₁, h₀, ← hr]
    simp only [pow_succ]
    ring

lemma roots (z r : ℂ) : ∃ x y : ℂ, x + y = z ∧ x * y = r := by
  let d := (z ^ 2 - 4 * r) ^ ((2 : ℂ)⁻¹)
  have hd : d ^ 2 = z ^ 2 - 4 * r := by
    simpa only [Nat.cast_ofNat] using Complex.cpow_nat_inv_pow (z ^ 2 - 4 * r) (n := 2) (by decide)
  refine ⟨(z + d) / 2, (z - d) / 2, by ring, ?_⟩
  linear_combination -hd / 4

noncomputable def e (t : ℝ) : ℂ := circleMap 0 1 t

lemma e_ne (t : ℝ) : e t ≠ 0 := by
  simp [e, circleMap_zero, Complex.exp_ne_zero]

lemma e_eval (t : ℝ) : e t = (↑(Real.cos t) : ℂ) + (↑(Real.sin t) : ℂ) * I := by
  simp [e, circleMap_zero, Complex.exp_ofReal_mul_I]

lemma e_pow (n : ℕ) (t : ℝ) : e t ^ n = e ((n : ℝ) * t) := by
  simp only [e, circleMap_zero_pow, one_pow]

lemma e_inv (t : ℝ) : (e t)⁻¹ = e (-t) := by
  simp only [e, circleMap_zero_inv, inv_one]

lemma e_real (t : ℝ) : (e t).re = Real.cos t := by simp [e, circleMap_zero_re]

noncomputable def normalize (z₀ u : ℂ) (A : ℝ) : ℂ[X] :=
  (X - C z₀) * C ((u * (A : ℂ))⁻¹)

lemma normalized_path (z₀ u : ℂ) {a b : ℝ} (hu : ‖u‖ = 1)
    (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    (normalize z₀ u (meanAxis a b)).eval (ellipsePath z₀ u a b t) =
      e t + (↑(ratio a b) : ℂ) * (e t)⁻¹ := by
  let A := meanAxis a b
  let r := ratio a b
  have hu' : u ≠ 0 := by intro h; simp [h] at hu
  have hA : (A : ℂ) ≠ 0 := by exact_mod_cast (meanAxis_pos ha hb).ne'
  have h₁ : a = A * (1 + r) := axis_left ha hb
  have h₂ : b = A * (1 - r) := axis_right ha hb
  simp only [normalize, eval_mul, eval_sub, eval_X, eval_C, ellipsePath, add_sub_cancel_left]
  change u * ((↑(a * Real.cos t) : ℂ) + (↑(b * Real.sin t) : ℂ) * I) *
    (u * (A : ℂ))⁻¹ = e t + (r : ℂ) * (e t)⁻¹
  rw [e_inv, e_eval t, e_eval (-t), Real.cos_neg, Real.sin_neg]
  field_simp [hu', hA]
  rw [h₁, h₂]
  push_cast
  ring

lemma faber_on_path_real (z₀ u : ℂ) {a b : ℝ} (hu : ‖u‖ = 1) (ha : 0 < a) (hb : 0 < b)
    (n : ℕ) (t : ℝ) :
    ((faber (↑(ratio a b) : ℂ) (2 * n)).eval
      ((normalize z₀ u (meanAxis a b)).eval (ellipsePath z₀ u a b t))).re =
        (1 + ratio a b ^ (2 * n)) * Real.cos (freq n t) := by
  let r := ratio a b
  rw [normalized_path z₀ u hu ha hb]
  have hp : e t * ((r : ℂ) * (e t)⁻¹) = (r : ℂ) := by
    rw [mul_left_comm, mul_inv_cancel₀ (e_ne t), mul_one]
  rw [faber_eval _ _ _ hp, mul_pow, e_inv, e_pow, e_pow]
  simp only [add_re, ← ofReal_pow, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, e_real]
  have h₁ : (↑(2 * n) : ℝ) * t = freq n t := by unfold freq; push_cast; ring
  have h₂ : (↑(2 * n) : ℝ) * -t = -freq n t := by rw [mul_neg, h₁]
  rw [h₁, h₂, Real.cos_neg]
  ring

lemma circle_speed (z₀ u : ℂ) {a : ℝ} (hu : ‖u‖ = 1) (ha : 0 < a) (t : ℝ) :
    ‖deriv (ellipsePath z₀ u a a) t‖ = a := by
  rw [speed z₀ u hu ha ha t]
  simp [meanAxis, ratio, wt, q]

lemma circle_rule (z₀ u : ℂ) {a : ℝ} (hu : ‖u‖ = 1) (ha : 0 < a)
    (p : ℂ[X]) :
    arcLengthIntegral z₀ u a a (fun z => p.eval z) = (↑(period * a) : ℂ) * p.eval z₀ := by
  let g : ℂ → ℂ := fun z => p.eval (z₀ + u * z)
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  have hm : Real.circleAverage g 0 a = g 0 :=
    (hg.differentiableOn (s := closure (Metric.ball 0 |a|))).diffContOnCl.circleAverage
  have hi : (∫ t in (0 : ℝ)..period, g (circleMap 0 a t)) = (↑period : ℂ) * p.eval z₀ := by
    unfold Real.circleAverage at hm
    change period⁻¹ • (∫ t in (0 : ℝ)..period, g (circleMap 0 a t)) = g 0 at hm
    have h := congrArg (fun z : ℂ => period • z) hm
    simp only [g, mul_zero, add_zero, Complex.real_smul, ofReal_inv, ← mul_assoc] at h
    rw [mul_inv_cancel₀ (by exact_mod_cast period_pos.ne' : (period : ℂ) ≠ 0), one_mul] at h
    exact h
  have hpath (t : ℝ) : z₀ + u * circleMap 0 a t = ellipsePath z₀ u a a t := by
    rw [circleMap_zero, Complex.exp_ofReal_mul_I, ellipsePath]
    push_cast
    ring
  calc
    _ = (a : ℂ) * (∫ t in (0 : ℝ)..period, g (circleMap 0 a t)) := by
      rw [← intervalIntegral.integral_const_mul]
      unfold arcLengthIntegral
      change (∫ t in (0 : ℝ)..period,
        p.eval (ellipsePath z₀ u a a t) * (↑‖deriv (ellipsePath z₀ u a a) t‖ : ℂ)) = _
      apply intervalIntegral.integral_congr
      intro t _
      change p.eval (ellipsePath z₀ u a a t) * (↑‖deriv (ellipsePath z₀ u a a) t‖ : ℂ) =
        (a : ℂ) * p.eval (z₀ + u * circleMap 0 a t)
      rw [circle_speed z₀ u hu ha t]
      rw [hpath, mul_comm]
    _ = _ := by rw [hi, ofReal_mul]; ring

lemma circle_quadrature (z₀ u : ℂ) {a : ℝ} (hu : ‖u‖ = 1) (ha : 0 < a) :
    IsArcLengthQuadratureDomain z₀ u a a := by
  refine ⟨1, fun _ => z₀, fun _ => (↑(period * a) : ℂ), ?_, ?_, ?_⟩
  · intro _
    exact ⟨0, 0, by simp, by norm_num⟩
  · intro _
    change (↑(period * a) : ℂ) ≠ 0
    exact_mod_cast (mul_pos period_pos ha).ne'
  · intro p
    simpa using circle_rule z₀ u hu ha p


lemma moment_edged (z₀ u : ℂ) {a b : ℝ} (hu : ‖u‖ = 1) (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    let A := meanAxis a b
    let r := ratio a b
    let p := (faber (r : ℂ) (2 * n)).comp (normalize z₀ u A)
    (arcLengthIntegral z₀ u a b (fun z => p.eval z)).re =
      A * (1 + r ^ (2 * n)) * moment r n := by
  let A := meanAxis a b
  let r := ratio a b
  let p := (faber (r : ℂ) (2 * n)).comp (normalize z₀ u A)
  let f : ℝ → ℂ := fun t => p.eval (ellipsePath z₀ u a b t) * (↑(A * wt r t) : ℂ)
  have hγ : Continuous (ellipsePath z₀ u a b) := by unfold ellipsePath; fun_prop
  have hf : Continuous f := by
    have hw : Continuous (wt r) := wt_continuous r
    unfold f
    fun_prop
  have hf₁ : (∫ t in (0 : ℝ)..period, (f t).re) = (∫ t in (0 : ℝ)..period, f t).re :=
    intervalIntegral.intervalIntegral_re (hf.intervalIntegrable _ _)
  change (arcLengthIntegral z₀ u a b (fun z => p.eval z)).re = _
  unfold arcLengthIntegral
  simp_rw [speed z₀ u hu ha hb]
  change (∫ t in (0 : ℝ)..period, f t).re = _
  rw [← hf₁]
  have hpoint (t : ℝ) : (f t).re =
      (A * (1 + r ^ (2 * n))) * (Real.cos (freq n t) * wt r t) := by
    simp only [f, Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, p, eval_comp]
    rw [faber_on_path_real z₀ u hu ha hb]
    ring
  simp_rw [hpoint]
  exact intervalIntegral.integral_const_mul _ _

lemma quadrature_exp (z₀ u : ℂ) {a b : ℝ} (hu : ‖u‖ = 1) (ha : 0 < a) (hb : 0 < b)
    (hq : IsArcLengthQuadratureDomain z₀ u a b) :
    let r := ratio a b
    ∃ (J : Type) (_ : Fintype J) (bases cs : J → ℂ), ∀ n : ℕ,
      (1 + (↑(r ^ 2) : ℂ) ^ n) * (↑(moment r n) : ℂ) = ∑ i, cs i * bases i ^ n := by
  classical
  let A := meanAxis a b
  let r := ratio a b
  let p (n : ℕ) := (faber (r : ℂ) (2 * n)).comp (normalize z₀ u A)
  have hA : (A : ℂ) ≠ 0 := by exact_mod_cast (meanAxis_pos ha hb).ne'
  obtain ⟨m, z, c, _, _, h⟩ := hq
  choose x y hsum hprod using fun i => roots ((normalize z₀ u A).eval (z i)) (r : ℂ)
  let L : Fin m ⊕ Fin m → ℂ := Sum.elim (fun i => x i ^ 2) (fun i => y i ^ 2)
  let w : Fin m ⊕ Fin m → ℂ := Sum.elim c c
  let T (n : ℕ) := ∑ i, w i * L i ^ n
  have reT (n : ℕ) : (T n).re = A * (1 + r ^ (2 * n)) * moment r n := by
    have hs : T n = ∑ i, c i * (p n).eval (z i) := by
      dsimp only [T]
      rw [Fintype.sum_sum_type, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      simp only [p, eval_comp, ← hsum i, faber_eval _ _ _ (hprod i), L, w, Sum.elim_inl,
        Sum.elim_inr, ← pow_mul, mul_add]
    rw [hs, ← h, moment_edged z₀ u hu ha hb n]
  let d : ℂ := 2 * (A : ℂ)
  let L' : (Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin m) → ℂ := Sum.elim L (fun i => conj (L i))
  let w' : (Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin m) → ℂ :=
    Sum.elim (fun i => w i / d) (fun i => conj (w i) / d)
  refine ⟨_, inferInstance, L', w', fun n => ?_⟩
  change (1 + (↑(r ^ 2) : ℂ) ^ n) * (↑(moment r n) : ℂ) = _
  rw [Fintype.sum_sum_type]
  have h₁ : (∑ i : Fin m ⊕ Fin m, w' (.inl i) * L' (.inl i) ^ n) = T n / d := by
    dsimp only [T]
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro i _
    change w i / d * L i ^ n = (w i * L i ^ n) / d
    ring
  have h₂ : (∑ i : Fin m ⊕ Fin m, w' (.inr i) * L' (.inr i) ^ n) = conj (T n) / d := by
    dsimp only [T]
    rw [map_sum, Finset.sum_div]
    apply sum_congr rfl
    intro i _
    change conj (w i) / d * conj (L i) ^ n = conj (w i * L i ^ n) / d
    simp only [map_mul, map_pow]
    ring
  rw [h₁, h₂, ← add_div, Complex.add_conj, reT]
  unfold d
  push_cast
  rw [← pow_mul]
  field_simp [hA]


/-- The coefficient at an isolated nonzero base is recovered by polynomial values and derivatives. -/
lemma isolate_atom {J : Type} (s : Finset J) (x A B : J → ℂ) (j : J) (hj : j ∈ s)
    (hx : x j ≠ 0) (hsep : ∀ i ∈ s, i ≠ j → x i ≠ x j)
    (hm : ∀ n : ℕ, ∑ i ∈ s, (A i + B i * (n : ℂ)) * x i ^ n = 0) :
    A j = 0 ∧ B j = 0 := by
  classical
  have hpoly (p : ℂ[X]) :
      (∑ i ∈ s, (A i * p.eval (x i) + B i * x i * p.derivative.eval (x i))) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [eval_add, derivative_add, mul_add]
      have h (i : J) :
          A i * p.eval (x i) + A i * q.eval (x i) +
            (B i * x i * p.derivative.eval (x i) + B i * x i * q.derivative.eval (x i)) =
          (A i * p.eval (x i) + B i * x i * p.derivative.eval (x i)) +
            (A i * q.eval (x i) + B i * x i * q.derivative.eval (x i)) := by ring
      simp only [h, sum_add_distrib, hp, hq, add_zero]
    | monomial n c =>
      calc
        _ = c * (∑ i ∈ s, (A i + B i * (n : ℂ)) * x i ^ n) := by
          rw [Finset.mul_sum]
          apply sum_congr rfl
          intro i _
          cases n with
          | zero => simp [mul_comm]
          | succ n =>
            simp only [eval_monomial, derivative_monomial, Nat.succ_sub_one, pow_succ]
            ring
        _ = _ := by rw [hm n, mul_zero]
  let p : ℂ[X] := ∏ i ∈ s.erase j, (X - C (x i))
  have hp0 (i : J) (hi : i ∈ s) (hne : i ≠ j) : p.eval (x i) = 0 := by
    dsimp only [p]
    rw [eval_prod]
    apply Finset.prod_eq_zero (mem_erase.mpr ⟨hne, hi⟩)
    simp
  have hpj : p.eval (x j) ≠ 0 := by
    dsimp only [p]
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (hsep i (mem_of_mem_erase hi) (ne_of_mem_erase hi)).symm
  let P := p ^ 2
  have hPj : P.eval (x j) ≠ 0 := by
    dsimp only [P]
    rw [eval_pow]
    exact pow_ne_zero _ hpj
  have hPa (i : J) (hi : i ∈ s) (hne : i ≠ j) : P.eval (x i) = 0 := by
    simp [P, hp0 i hi hne]
  have hPb (i : J) (hi : i ∈ s) (hne : i ≠ j) : P.derivative.eval (x i) = 0 := by
    simp [P, Polynomial.derivative_sq, hp0 i hi hne]
  let Q := (X - C (x j)) * P
  have hQj₀ : Q.eval (x j) = 0 := by simp [Q]
  have hQj₁ : Q.derivative.eval (x j) = P.eval (x j) := by
    simp [Q, Polynomial.derivative_mul]
  have hb := hpoly Q
  rw [sum_eq_single_of_mem j hj] at hb
  · rw [hQj₀, hQj₁, mul_zero, zero_add] at hb
    have hb' : B j = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right hPj)).resolve_right hx
    have ha := hpoly P
    rw [sum_eq_single_of_mem j hj] at ha
    · rw [hb', zero_mul, zero_mul, add_zero] at ha
      exact ⟨(mul_eq_zero.mp ha).resolve_right hPj, hb'⟩
    · intro i hi hne
      simp [hPa i hi hne, hPb i hi hne]
  · intro i hi hne
    simp [Q, Polynomial.derivative_mul, hPa i hi hne, hPb i hi hne]

lemma group_atoms {J : Type} [Fintype J] (x c : J → ℂ) :
    ∃ (s : Finset ℂ) (w : ℂ → ℂ), (∀ z ∈ s, w z ≠ 0) ∧
      (∀ n : ℕ, (∑ z ∈ s, w z * z ^ n) = ∑ i, c i * x i ^ n) := by
  classical
  let t := (univ : Finset J).image x
  let w (z : ℂ) := ∑ i ∈ (univ : Finset J).filter (fun i => x i = z), c i
  let s := t.filter (fun z => w z ≠ 0)
  refine ⟨s, w, fun z hz => (mem_filter.mp hz).2, fun n => ?_⟩
  have h₁ : (∑ z ∈ s, w z * z ^ n) = ∑ z ∈ t, w z * z ^ n := by
    dsimp only [s]
    rw [sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases hz : w z = 0 <;> simp [hz]
  have h₂ : (∑ z ∈ t, ∑ i ∈ (univ : Finset J).filter (fun i => x i = z), c i * x i ^ n) =
      ∑ i, c i * x i ^ n :=
    sum_fiberwise_of_maps_to (s := (univ : Finset J)) (t := t)
      (fun i hi => mem_image_of_mem x hi) _
  rw [h₁, ← h₂]
  apply sum_congr rfl
  intro z _
  dsimp only [w]
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

lemma no_exp_moments {r : ℝ} (hr : |r| < 1) (hr₀ : r ≠ 0) {J : Type} [Fintype J]
    (x c : J → ℂ)
    (hm : ∀ n : ℕ, (1 + (↑(r ^ 2) : ℂ) ^ n) * (↑(moment r n) : ℂ) =
      ∑ i, c i * x i ^ n) : False := by
  classical
  obtain ⟨s, w, hw, hgroup⟩ := group_atoms x c
  let d : ℂ := (↑(r ^ 2) : ℂ)
  let R : ℂ := (r : ℂ)
  let C : ℂ := 1 + R ^ 2
  let S (n : ℕ) := ∑ z ∈ s, w z * z ^ n
  have hS (n : ℕ) : (1 + d ^ n) * (↑(moment r n) : ℂ) = S n :=
    (hm n).trans (hgroup n).symm
  have hpositive (n : ℕ) : 1 + d ^ n ≠ 0 := by
    dsimp [d]
    exact_mod_cast (show 1 + (r ^ 2) ^ n ≠ 0 by positivity)
  have hnonzero : ∃ z ∈ s, z ≠ 0 := by
    by_contra hn
    push Not at hn
    have hzero (n : ℕ) (hn' : 0 < n) : moment r n = 0 := by
      have he : S n = 0 := by
        unfold S
        apply sum_eq_zero
        intro z hz
        rw [hn z hz, zero_pow hn'.ne', mul_zero]
      have h := (mul_eq_zero.mp ((hS n).trans he)).resolve_left (hpositive n)
      exact_mod_cast h
    have h := moment_recurrence hr 0
    norm_num [hzero 1 (by decide), hzero 2 (by decide)] at h
    exact (moment_zero_pos hr).ne' (h.resolve_left hr₀)
  obtain ⟨z₀, hz₀, hmax⟩ := s.exists_max_image (fun z : ℂ => ‖z‖)
    (by obtain ⟨z, hz, _⟩ := hnonzero; exact ⟨z, hz⟩)
  have hz₀' : z₀ ≠ 0 := by
    obtain ⟨z, hz, hne⟩ := hnonzero
    exact norm_pos_iff.mp ((norm_pos_iff.mpr hne).trans_le (hmax z hz))
  have hd : ‖d‖ < 1 := by
    have hnorm : ‖d‖ = r ^ 2 := by simp [d]
    rw [hnorm]
    have hsq : r ^ 2 < (1 : ℝ) ^ 2 := sq_lt_sq.mpr (by simpa using hr)
    simpa using hsq

  have hclear (n : ℕ) :
      ((2 * n + 5) * R) * S (n + 2) * (1 + d ^ (n + 1)) * (1 + d ^ n) -
      (2 * (n + 1) * C) * S (n + 1) * (1 + d ^ (n + 2)) * (1 + d ^ n) +
      ((2 * n - 1) * R) * S n * (1 + d ^ (n + 2)) * (1 + d ^ (n + 1)) = 0 := by
    have h : ((2 * n + 5) * R) * (↑(moment r (n + 2)) : ℂ) -
        (2 * (n + 1) * C) * (↑(moment r (n + 1)) : ℂ) +
        ((2 * n - 1) * R) * (↑(moment r n) : ℂ) = 0 := by
      have hh := congrArg (fun x : ℝ => (x : ℂ)) (moment_recurrence hr n)
      push_cast at hh
      exact hh
    rw [← hS (n + 2), ← hS (n + 1), ← hS n]
    linear_combination (1 + d ^ (n + 2)) * (1 + d ^ (n + 1)) * (1 + d ^ n) * h

  let high : Fin 3 → ℂ := ![1, 1 + d, d]
  let mid : Fin 3 → ℂ := ![1, 1 + d ^ 2, d ^ 2]
  let low : Fin 3 → ℂ := ![1, d + d ^ 2, d ^ 3]
  let bases (p : ℂ × Fin 3) : ℂ := p.1 * d ^ p.2.val
  let A (p : ℂ × Fin 3) : ℂ :=
    w p.1 * (5 * R * p.1 ^ 2 * high p.2 - 2 * C * p.1 * mid p.2 - R * low p.2)
  let B (p : ℂ × Fin 3) : ℂ :=
    w p.1 * (2 * R * p.1 ^ 2 * high p.2 - 2 * C * p.1 * mid p.2 + 2 * R * low p.2)

  have hexp (n : ℕ) :
      (∑ p ∈ s.product (univ : Finset (Fin 3)), (A p + B p * (n : ℂ)) * bases p ^ n) = 0 := by
    let F (z : ℂ) : ℂ :=
      ((2 * n + 5) * R) * w z * z ^ (n + 2) * (1 + d ^ (n + 1)) * (1 + d ^ n) -
      (2 * (n + 1) * C) * w z * z ^ (n + 1) * (1 + d ^ (n + 2)) * (1 + d ^ n) +
      ((2 * n - 1) * R) * w z * z ^ n * (1 + d ^ (n + 2)) * (1 + d ^ (n + 1))
    calc
      _ = ∑ z ∈ s, F z := by
        change (∑ p ∈ s ×ˢ (univ : Finset (Fin 3)), (A p + B p * (n : ℂ)) * bases p ^ n) = _
        rw [Finset.sum_product]
        apply sum_congr rfl
        intro z _
        simp only [F, Fin.sum_univ_three, A, B, bases, high, mid, low, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
          Function.comp_apply, Fin.succ_zero_eq_one, Fin.val_zero, Fin.val_one,
          show (2 : Fin 3).val = 2 by decide, pow_zero, pow_one,
          mul_one, mul_pow, pow_add]
        simp only [pow_two d, mul_pow]
        ring
      _ = _ := by
        have h := hclear n
        unfold S at h
        simp only [Finset.mul_sum, Finset.sum_mul] at h
        rw [← sum_sub_distrib, ← sum_add_distrib] at h
        refine Eq.trans (sum_congr rfl fun z _ => ?_) h
        dsimp only [F]
        ring

  have hwitness : (z₀, (0 : Fin 3)) ∈ s.product (univ : Finset (Fin 3)) :=
    mem_product.mpr ⟨hz₀, mem_univ _⟩
  have heBase : bases (z₀, 0) = z₀ := by simp [bases]
  have hsep (p : ℂ × Fin 3) (hp : p ∈ s.product (univ : Finset (Fin 3)))
      (hp₀ : p ≠ (z₀, 0)) : bases p ≠ bases (z₀, 0) := by
    rcases p with ⟨z, i⟩
    rw [heBase]
    by_cases hi : i = 0
    · subst i
      simpa [bases, Prod.ext_iff] using hp₀
    · have hh : ‖d‖ ^ i.val < 1 :=
        pow_lt_one₀ (norm_nonneg _) hd (fun h => hi (Fin.ext h))
      have hz := hmax z (mem_product.mp hp).1
      have hlt : ‖bases (z, i)‖ < ‖z₀‖ := by
        simp only [bases, norm_mul, norm_pow]
        calc
          ‖z‖ * ‖d‖ ^ i.val ≤ ‖z₀‖ * ‖d‖ ^ i.val :=
            mul_le_mul_of_nonneg_right hz (pow_nonneg (norm_nonneg _) _)
          _ < ‖z₀‖ * 1 := mul_lt_mul_of_pos_left hh (norm_pos_iff.mpr hz₀')
          _ = _ := mul_one _
      exact fun h => (ne_of_lt hlt) (congrArg norm h)

  obtain ⟨ha, hb⟩ := isolate_atom _ bases A B _ hwitness (by rwa [heBase]) hsep hexp
  have hA : 5 * R * z₀ ^ 2 - 2 * C * z₀ - R = 0 := by
    have h := hw z₀ hz₀
    simp only [A, high, mid, low, Matrix.cons_val_zero, mul_one] at ha
    exact (mul_eq_zero.mp ha).resolve_left h
  have hB : 2 * R * z₀ ^ 2 - 2 * C * z₀ + 2 * R = 0 := by
    have h := hw z₀ hz₀
    simp only [B, high, mid, low, Matrix.cons_val_zero, mul_one] at hb
    exact (mul_eq_zero.mp hb).resolve_left h
  have hR : R ≠ 0 := by
    change (↑r : ℂ) ≠ 0
    exact_mod_cast hr₀
  have hz₂ : z₀ ^ 2 = 1 := by
    have h : R * (z₀ ^ 2 - 1) = 0 := by linear_combination (1 / 3 : ℂ) * hA - (1 / 3 : ℂ) * hB
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hR)
  have hCZ : C * z₀ = 2 * R := by
    rw [hz₂] at hB
    linear_combination (-1 / 2 : ℂ) * hB
  have h₂ := congrArg (fun z : ℂ => z ^ 2) hCZ
  change (C * z₀) ^ 2 = (2 * R) ^ 2 at h₂
  rw [mul_pow, hz₂, mul_one] at h₂
  have he : (1 + r ^ 2) ^ 2 = (2 * r) ^ 2 := by
    change (1 + (↑r : ℂ) ^ 2) ^ 2 = (2 * (↑r : ℂ)) ^ 2 at h₂
    exact_mod_cast h₂
  have hne : 0 < (1 - r ^ 2) ^ 2 :=
    pow_pos (sub_pos.mpr (by simpa [d, abs_of_nonneg (sq_nonneg r)] using hd)) _
  nlinarith only [he, hne]

end OMA.X_mo_200408

open OMA.X_mo_200408 OMA.S_mo_200408

theorem OMA.solution : type_of% @OMA.S_mo_200408.main := by
  intro z₀ u a b hu ha hb
  constructor
  · intro h
    by_contra hne
    obtain ⟨J, hJ, xs, cs, hm⟩ := quadrature_exp z₀ u hu ha hb h
    exact no_exp_moments (ratio_lt_one ha hb) (ratio_ne_zero ha hb hne) xs cs hm
  · rintro rfl
    exact circle_quadrature _ _ hu ha
