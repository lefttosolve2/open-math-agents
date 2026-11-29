import OMAStatements.S_mo_351975
import Mathlib

namespace Aux351975
open MeasureTheory Filter Set Real

lemma key (N : ℕ) (t : ℝ) :
    2 * sin (t/2) * ∑ n ∈ Finset.range N, cos ((n:ℝ) * t) = sin (((N:ℝ) - 1/2) * t) + sin (t/2) := by
  induction N with
  | zero =>
    have : (((0:ℕ):ℝ) - 1/2) * t = -(t/2) := by push_cast; ring
    rw [this, sin_neg]
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have e1 : (((N+1 : ℕ):ℝ) - 1/2) * t = (N:ℝ) * t + t/2 := by push_cast; ring
    have e2 : ((N:ℝ) - 1/2) * t = (N:ℝ) * t - t/2 := by ring
    rw [e1, e2, sin_add, sin_sub]
    ring

noncomputable def g (θ : ℝ) : ℝ := 1 / (2 * sin (sin θ / 2)) - cos θ / sin θ

lemma pos_facts (θ : ℝ) (hθ : θ ∈ Ioo 0 (π/2)) :
    0 < sin θ ∧ 0 < cos θ ∧ 0 < sin (sin θ / 2) := by
  have h1 : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
  have h2 : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  refine ⟨h1, h2, sin_pos_of_pos_of_lt_pi (by linarith) ?_⟩
  linarith [sin_le_one θ, pi_gt_three]

lemma g_bound (θ : ℝ) (hθ : θ ∈ Ioo 0 (π/2)) : ‖g θ‖ ≤ 2 := by
  obtain ⟨hs, hc, hh⟩ := pos_facts θ hθ
  have hs1 := sin_le_one θ
  have hc1 := cos_le_one θ
  have hsum : 1 ≤ sin θ + cos θ := by
    nlinarith [sin_sq_add_cos_sq θ, mul_pos hs hc]
  have hA : |1 / (2 * sin (sin θ / 2)) - 1 / sin θ| ≤ 1 := by
    have hx : 0 < sin θ / 2 := by linarith
    have l1 : sin (sin θ / 2) ≤ sin θ / 2 := sin_le hx.le
    have l2 : sin θ / 2 - (sin θ / 2)^3 / 4 < sin (sin θ / 2) := by
      have h6 := sin_gt_sub_cube hx
      have h7 : 0 < (sin θ / 2)^3 := pow_pos hx 3
      linarith
    generalize sin θ = s at *
    generalize sin (s/2) = q at *
    have hs2 : s^2 ≤ 1 := by nlinarith
    have hs3 : s^3 ≤ s := by nlinarith [mul_le_mul_of_nonneg_left hs2 hs.le]
    have hq : s / 4 ≤ q := by nlinarith
    have e : 1 / (2 * q) - 1 / s = (s - 2 * q) / (2 * q * s) := by
      field_simp
    have n0 : 0 ≤ s - 2 * q := by linarith
    have d0 : 0 < 2 * q * s := by positivity
    rw [e, abs_of_nonneg (div_nonneg n0 d0.le), div_le_one d0]
    have : s^2 / 2 ≤ 2 * q * s := by nlinarith [mul_le_mul_of_nonneg_right hq hs.le]
    have : s - 2 * q ≤ s^3 / 16 := by nlinarith
    have : s^3 ≤ s^2 := by nlinarith [mul_le_mul_of_nonneg_left (show s ≤ 1 by linarith) (sq_nonneg s)]
    nlinarith [sq_nonneg s]
  have hB : |(1 - cos θ) / sin θ| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (by linarith) hs.le), div_le_one hs]
    linarith
  have e : g θ = (1 / (2 * sin (sin θ / 2)) - 1 / sin θ) + (1 - cos θ) / sin θ := by
    unfold g; ring
  rw [Real.norm_eq_abs, e]
  exact (abs_add_le _ _).trans (by linarith)

lemma gm : Measurable g := by
  unfold g
  fun_prop

lemma RL : Tendsto (fun M : ℝ => ∫ θ in Ioo 0 (π/2), g θ * sin (M * sin θ)) atTop (nhds 0) := by
  have hder : ∀ x ∈ Ioo 0 (π/2), HasDerivWithinAt sin (cos x) (Ioo 0 (π/2)) x :=
    fun x _ => (hasDerivAt_sin x).hasDerivWithinAt
  have hinj : InjOn sin (Ioo 0 (π/2)) := by
    apply injOn_sin.mono
    intro x hx
    exact ⟨by linarith [hx.1, pi_pos], hx.2.le⟩
  have hmeas : MeasurableSet (sin '' Ioo 0 (π/2)) :=
    measurableSet_Ioo.image_of_continuousOn_injOn continuous_sin.continuousOn hinj
  let f : ℝ → ℝ := fun u => g (arcsin u) / cos (arcsin u)
  have hf1 : ∀ x ∈ Ioo 0 (π/2), |cos x| * f (sin x) = g x := by
    intro x hx
    have hc := (pos_facts x hx).2.1
    have : arcsin (sin x) = x := arcsin_sin (by linarith [hx.1, pi_pos]) hx.2.le
    simp only [f, this, abs_of_pos hc]
    field_simp
  have hgi : IntegrableOn g (Ioo 0 (π/2)) :=
    IntegrableOn.of_bound measure_Ioo_lt_top gm.aestronglyMeasurable 2
      (ae_restrict_of_forall_mem measurableSet_Ioo g_bound)
  have hf : IntegrableOn f (sin '' Ioo 0 (π/2)) := by
    rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hder hinj]
    refine hgi.congr_fun (fun x hx => ?_) measurableSet_Ioo
    simp only [smul_eq_mul]
    exact (hf1 x hx).symm
  let F : ℝ → ℂ := (sin '' Ioo 0 (π/2)).indicator (fun u => (f u : ℂ))
  have hF : Integrable F := (integrable_indicator_iff hmeas).2 hf.ofReal
  have hw : Tendsto (fun M : ℝ => -M / (2 * π)) atTop (cocompact ℝ) := by
    refine Tendsto.mono_right ?_ atBot_le_cocompact
    exact tendsto_neg_atTop_atBot.atBot_div_const (by positivity)
  have h := (Complex.continuous_im.tendsto 0).comp
    ((Real.tendsto_integral_exp_smul_cocompact F).comp hw)
  rw [Complex.zero_im] at h
  refine h.congr (fun M => ?_)
  simp only [Function.comp_apply]
  have e1 : ∀ v : ℝ, Real.fourierChar (-(v * (-M / (2 * π)))) • F v
      = Complex.exp (((M * v : ℝ) : ℂ) * Complex.I) * F v := by
    intro v
    have : 2 * π * (-(v * (-M / (2 * π)))) = M * v := by field_simp
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, this]
  simp only [e1]
  have hint : Integrable (fun v : ℝ => Complex.exp (((M * v : ℝ) : ℂ) * Complex.I) * F v) := by
    refine hF.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun v => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint]
  have e2 : ∀ v : ℝ, Complex.imCLM (Complex.exp (((M * v : ℝ) : ℂ) * Complex.I) * F v)
      = (sin '' Ioo 0 (π/2)).indicator (fun u => f u * sin (M * u)) v := by
    intro v
    by_cases hv : v ∈ sin '' Ioo 0 (π/2)
    · simp only [F, indicator_of_mem hv, Complex.imCLM_apply, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, mul_zero, zero_add]
      ring
    · simp only [F, indicator_of_notMem hv, mul_zero, map_zero]
  simp only [e2]
  rw [integral_indicator hmeas,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hinj]
  refine setIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
  simp only [smul_eq_mul]
  rw [← mul_assoc, hf1 x hx]

lemma sincLim : ∃ L : ℝ, Tendsto (fun M : ℝ => ∫ x in (0:ℝ)..M, sinc x) atTop (nhds L) := by
  have hi : IntegrableOn (fun x : ℝ => cos x * (x^2)⁻¹) (Ioi 1) := by
    have h0 : IntegrableOn (fun x : ℝ => x ^ (-2:ℝ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    refine Integrable.mono' h0 (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
    have x0 : (0:ℝ) < x := lt_trans one_pos hx
    rw [rpow_neg x0.le, rpow_two, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show (0:ℝ) ≤ (x^2)⁻¹ by positivity)]
    exact mul_le_of_le_one_left (by positivity) (abs_cos_le_one x)
  have hT := intervalIntegral_tendsto_integral_Ioi 1 hi tendsto_id
  have hc : Tendsto (fun M : ℝ => cos M * M⁻¹) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop 0] with M hM
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hM)]
    exact mul_le_of_le_one_left (inv_pos.2 hM).le (abs_cos_le_one M)
  refine ⟨_, ((tendsto_const_nhds (x := (∫ x in (0:ℝ)..1, sinc x) + cos 1)).sub hc).sub hT |>.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with M hM
  have pos : ∀ x ∈ uIcc 1 M, (0:ℝ) < x := by
    intro x hx
    rw [uIcc_of_le hM] at hx
    linarith [hx.1]
  have i1 : IntervalIntegrable sinc volume 1 M := continuous_sinc.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x : ℝ => cos x * (x^2)⁻¹) volume 1 M := by
    apply ContinuousOn.intervalIntegrable
    exact continuous_cos.continuousOn.mul ((continuousOn_pow 2).inv₀ fun x hx => (pow_pos (pos x hx) 2).ne')
  have ftc : ∫ x in (1:ℝ)..M, (sinc x + cos x * (x^2)⁻¹) = (-(cos M * M⁻¹)) - (-(cos 1 * (1:ℝ)⁻¹)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -(cos x * x⁻¹)) (fun x hx => ?_) (i1.add i2)
    have x0 := (pos x hx).ne'
    have d := ((hasDerivAt_cos x).mul (hasDerivAt_inv x0)).neg
    refine d.congr_deriv ?_
    rw [sinc_of_ne_zero x0]
    ring
  rw [intervalIntegral.integral_add i1 i2, inv_one, mul_one] at ftc
  have adj := intervalIntegral.integral_add_adjacent_intervals
    (continuous_sinc.intervalIntegrable (μ := volume) 0 1) i1
  simp only [id_eq]
  linarith

end Aux351975

open MeasureTheory Filter Set Real Aux351975 in
open OMA.S_mo_351975 in
theorem OMA.solution : type_of% @OMA.S_mo_351975.main := by
  obtain ⟨L, hL⟩ := sincLim
  have hM : Tendsto (fun N : ℕ => (N:ℝ) - 1/2) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(1/2):ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim := (((RL.comp hM).add (hL.comp hM)).add_const (π/4)).const_mul (2/π)
  refine ⟨_, hlim.congr (fun N => ?_)⟩
  simp only [Function.comp_apply]
  have hp : (0:ℝ) ≤ π/2 := by positivity
  have half : ∀ n : ℕ, J0 n = (2/π) * ∫ θ in (0:ℝ)..(π/2), cos (n * sin θ) := by
    intro n
    have hc : Continuous (fun θ : ℝ => cos (n * sin θ)) := by fun_prop
    have s := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ => cos (n * sin θ)) π (a := 0) (b := π/2)
    simp only [sin_pi_sub, sub_zero] at s
    rw [show π - π/2 = π/2 by ring] at s
    unfold J0
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π/2)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), ← s]
    ring
  simp only [half]
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum
    (fun n _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  congr 1
  have hM0 : (N:ℝ) - 1/2 ≠ 0 := by
    intro h
    have h2 : ((2*N : ℕ) : ℝ) = ((1:ℕ):ℝ) := by push_cast; linarith
    have := Nat.cast_injective h2
    omega
  generalize hm : (N:ℝ) - 1/2 = M at *
  have sub : ∫ θ in (0:ℝ)..(π/2), sinc (M * sin θ) * (M * cos θ) = ∫ x in (0:ℝ)..M, sinc x := by
    have := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π/2)
      (f := fun θ => M * sin θ) (f' := fun θ => M * cos θ) (g := sinc)
      (fun x _ => (hasDerivAt_sin x).const_mul M) (Continuous.continuousOn (by fun_prop)) continuous_sinc
    simpa [Function.comp_def] using this
  rw [← sub, intervalIntegral.integral_of_le hp, intervalIntegral.integral_of_le hp,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have i1 : IntegrableOn (fun θ => g θ * sin (M * sin θ)) (Ioo 0 (π/2)) := by
    refine IntegrableOn.of_bound measure_Ioo_lt_top
      (gm.mul (by fun_prop)).aestronglyMeasurable 2
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_)
    rw [norm_mul]
    have a := g_bound x hx
    have b : ‖sin (M * sin x)‖ ≤ 1 := abs_sin_le_one _
    exact (mul_le_mul a b (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have i2 : IntegrableOn (fun θ => sinc (M * sin θ) * (M * cos θ)) (Ioo 0 (π/2)) :=
    (Continuous.integrableOn_Icc (a := 0) (b := π/2)
      ((continuous_sinc.comp (by fun_prop)).mul (by fun_prop))).mono_set Ioo_subset_Icc_self
  have i3 : IntegrableOn (fun _ : ℝ => (1/2:ℝ)) (Ioo 0 (π/2)) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have c : ∫ _ in Ioo (0:ℝ) (π/2), (1/2:ℝ) = π/4 := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le hp, smul_eq_mul]
    ring
  rw [← c, ← integral_add i1 i2]
  rw [← integral_add (by exact i1.add i2) i3]
  refine setIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
  obtain ⟨hs, _, hh⟩ := pos_facts θ hθ
  have k := key N (sin θ)
  rw [hm] at k
  have e : ∑ n ∈ Finset.range N, cos ((n:ℝ) * sin θ)
      = (sin (M * sin θ) + sin (sin θ / 2)) / (2 * sin (sin θ / 2)) := by
    rw [eq_div_iff (by positivity), ← k]
    ring
  simp only [e, g]
  rw [sinc_of_ne_zero (mul_ne_zero hM0 hs.ne')]
  have := hs.ne'
  have := hh.ne'
  field_simp
  ring
