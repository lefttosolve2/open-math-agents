import OMAStatements.S_mo_346445

open OMA.S_mo_346445
open MeasureTheory Filter Topology Finset Complex

namespace MO346445

/-! ## The sine series `∑ sin (n θ) / n = (π - θ) / 2` on `(0, 2π)` -/

lemma exp_ne_one {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 2 * Real.pi) :
    Complex.exp (θ * I) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have him := congrArg Complex.im hn
  simp at him
  have hpi := Real.pi_pos
  have hn0 : (0 : ℝ) < n := by
    by_contra hc
    push Not at hc
    nlinarith
  have hn1 : (n : ℝ) < 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have a : (0 : ℤ) < n := by exact_mod_cast hn0
  have b : n < (1 : ℤ) := by exact_mod_cast hn1
  omega

lemma cos_lt_one' {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 2 * Real.pi) : Real.cos θ < 1 := by
  rcases (Real.cos_le_one θ).lt_or_eq with h | h
  · exact h
  · exfalso
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h1).mp h
    linarith

lemma arg_one_sub {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 2 * Real.pi) :
    Complex.arg (1 - Complex.exp (θ * I)) = (θ - Real.pi) / 2 := by
  have hs : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos : Real.cos ((θ - Real.pi) / 2) = Real.sin (θ / 2) := by
    rw [show (θ - Real.pi) / 2 = θ / 2 - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
  have hsin : Real.sin ((θ - Real.pi) / 2) = -Real.cos (θ / 2) := by
    rw [show (θ - Real.pi) / 2 = θ / 2 - Real.pi / 2 by ring, Real.sin_sub_pi_div_two]
  have hc2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_sq_add_sin_sq (θ / 2)
    have h2 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    linarith
  have hs2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h2 := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at h2
  have e : 1 - Complex.exp (θ * I) = ((2 * Real.sin (θ / 2) : ℝ) : ℂ) *
      (Complex.cos ((θ - Real.pi) / 2 : ℝ) + Complex.sin ((θ - Real.pi) / 2 : ℝ) * I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.I_re, Complex.I_im]
      rw [hc2]
      ring
    · simp only [Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.I_re, Complex.I_im]
      rw [hs2]
      ring
  rw [e, Complex.arg_real_mul _ (by linarith),
    Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩]

lemma im_term (θ : ℝ) (i : ℕ) :
    ((Complex.exp (θ * I)) ^ i / (i : ℂ)).im = Real.sin (i * θ) / i := by
  rw [← Complex.exp_nat_mul, Complex.div_natCast_im]
  congr 1
  rw [show (i : ℂ) * (θ * I) = ((i * θ : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_im _

theorem saw {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 2 * Real.pi) :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, Real.sin (n * θ) / n) atTop
      (𝓝 ((Real.pi - θ) / 2)) := by
  have hw1 : ‖Complex.exp (θ * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hwne : Complex.exp (θ * I) ≠ 1 := exp_ne_one h0 h1
  have hbound : ∀ n, ‖∑ i ∈ range n, Complex.exp (θ * I) ^ (i + 1)‖ ≤
      2 / ‖Complex.exp (θ * I) - 1‖ := by
    intro n
    have : ∑ i ∈ range n, Complex.exp (θ * I) ^ (i + 1) =
        Complex.exp (θ * I) * ((Complex.exp (θ * I) ^ n - 1) / (Complex.exp (θ * I) - 1)) := by
      rw [← geom_sum_eq hwne, mul_sum]
      exact sum_congr rfl (fun i _ => by ring)
    rw [this, norm_mul, hw1, one_mul, norm_div]
    gcongr
    calc ‖Complex.exp (θ * I) ^ n - 1‖ ≤ ‖Complex.exp (θ * I) ^ n‖ + ‖(1 : ℂ)‖ :=
          norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hw1, one_pow, norm_one]; norm_num
  have hcs : CauchySeq (fun n => ∑ i ∈ range n,
      (1 / ((i : ℝ) + 1)) • Complex.exp (θ * I) ^ (i + 1)) := by
    refine Antitone.cauchySeq_series_mul_of_tendsto_zero_of_bounded ?_
      tendsto_one_div_add_atTop_nhds_zero_nat hbound
    intro a b hab
    apply one_div_le_one_div_of_le (by positivity)
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcs
  have hc : Tendsto (fun N => ∑ i ∈ range N, Complex.exp (θ * I) ^ i / (i : ℂ)) atTop (𝓝 l) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine hl.congr (fun n => ?_)
    rw [sum_range_succ']
    simp only [Nat.cast_zero, div_zero, add_zero]
    refine sum_congr rfl (fun i _ => ?_)
    rw [Complex.real_smul]
    push_cast
    ring
  have hA := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hc
  have hEq : (fun z => ∑' n : ℕ, Complex.exp (θ * I) ^ n / (n : ℂ) * z ^ n)
      =ᶠ[(𝓝[<] (1 : ℝ)).map ((↑) : ℝ → ℂ)]
      (fun z => -Complex.log (1 - z * Complex.exp (θ * I))) := by
    rw [Filter.EventuallyEq, Filter.eventually_map]
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    have hxw : ‖(x : ℂ) * Complex.exp (θ * I)‖ < 1 := by
      rw [norm_mul, hw1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
      exact hx.2
    rw [← (Complex.hasSum_taylorSeries_neg_log hxw).tsum_eq]
    congr 1
    ext n
    rw [mul_pow]
    ring
  have hslit : 1 - Complex.exp (θ * I) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
    linarith [cos_lt_one' h0 h1]
  have hmap : Tendsto ((↑) : ℝ → ℂ) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    have := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    simpa using this
  have hca : ContinuousAt (fun z : ℂ => -Complex.log (1 - z * Complex.exp (θ * I))) 1 := by
    have hin : ContinuousAt (fun z : ℂ => 1 - z * Complex.exp (θ * I)) 1 := by fun_prop
    have h2 : ContinuousAt Complex.log (1 - (1 : ℂ) * Complex.exp (θ * I)) := by
      rw [one_mul]
      exact continuousAt_clog hslit
    exact (ContinuousAt.comp (g := Complex.log)
      (f := fun z : ℂ => 1 - z * Complex.exp (θ * I)) h2 hin).neg
  have hcont : Tendsto (fun z : ℂ => -Complex.log (1 - z * Complex.exp (θ * I)))
      ((𝓝[<] (1 : ℝ)).map ((↑) : ℝ → ℂ)) (𝓝 (-Complex.log (1 - Complex.exp (θ * I)))) := by
    have := hca.tendsto.comp hmap
    rw [Function.comp_def] at this
    simp only [one_mul] at this
    exact tendsto_map'_iff.mpr this
  have hl_eq : l = -Complex.log (1 - Complex.exp (θ * I)) :=
    tendsto_nhds_unique hA (Tendsto.congr' hEq.symm hcont)
  have him := (Complex.continuous_im.tendsto l).comp hc
  have hlim : l.im = (Real.pi - θ) / 2 := by
    rw [hl_eq, Complex.neg_im, Complex.log_im, arg_one_sub h0 h1]
    ring
  rw [← hlim]
  refine him.congr (fun N => ?_)
  simp only [Function.comp_apply, Complex.im_sum]
  exact sum_congr rfl (fun i _ => im_term θ i)

/-! ## Integrals of radial functions over the unit ball of `ℝ³` -/

lemma vol_ball :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4 * Real.pi / 3 := by
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_odd (k := 1) (by simp)]
  have h3 : Nat.doubleFactorial (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) = 3 := by
    rw [finrank_euclideanSpace_fin]; rfl
  rw [h3, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  push_cast
  ring

lemma radial (g : ℝ → ℝ) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, g ‖x‖ =
      4 * Real.pi * ∫ r in (0 : ℝ)..1, r ^ 2 * g r := by
  have h1 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, g ‖x‖ =
      ∫ x : EuclideanSpace ℝ (Fin 3), (fun r : ℝ => if r < 1 then g r else 0) ‖x‖ := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    congr 1
    ext x
    simp only [Set.indicator, Metric.mem_ball, dist_zero_right]
  rw [h1, integral_fun_norm_addHaar volume (fun r : ℝ => if r < 1 then g r else 0), vol_ball,
    finrank_euclideanSpace_fin]
  have h2 : ∫ y in Set.Ioi (0 : ℝ), y ^ (3 - 1) • (if y < 1 then g y else 0) =
      ∫ r in (0 : ℝ)..1, r ^ 2 * g r := by
    have e : (fun y : ℝ => y ^ (3 - 1) • (if y < 1 then g y else 0)) =
        (Set.Iio (1 : ℝ)).indicator (fun y => y ^ 2 * g y) := by
      ext y
      simp only [Set.indicator, Set.mem_Iio, smul_eq_mul]
      split_ifs <;> simp
    rw [e, setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [h2, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

lemma radial' (f : EuclideanSpace ℝ (Fin 3) → ℝ) (g : ℝ → ℝ) (hfg : ∀ x, f x = g ‖x‖) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, f x =
      4 * Real.pi * ∫ r in (0 : ℝ)..1, r ^ 2 * g r := by
  rw [show f = fun x => g ‖x‖ from funext hfg]
  exact radial g

/-! ## Coefficients and orthonormality -/

lemma sqrt_sq_two_pi : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
  Real.mul_self_sqrt (by positivity)

lemma integral_sin_k (k : ℕ) (hk : 1 ≤ k) :
    ∫ r in (0 : ℝ)..1, Real.sin (k * Real.pi * r) = (1 - Real.cos (k * Real.pi)) / (k * Real.pi) := by
  have hk' : (k : ℝ) * Real.pi ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have := Real.pi_pos
    positivity
  rw [intervalIntegral.integral_comp_mul_left Real.sin hk', integral_sin, mul_zero, mul_one,
    Real.cos_zero, smul_eq_mul]
  field_simp

lemma integral_cos_int (m : ℤ) (hm : m ≠ 0) :
    ∫ r in (0 : ℝ)..1, Real.cos (m * Real.pi * r) = 0 := by
  have hm' : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by exact_mod_cast hm) Real.pi_pos.ne'
  rw [intervalIntegral.integral_comp_mul_left Real.cos hm', integral_cos, mul_zero, mul_one,
    Real.sin_zero, Real.sin_int_mul_pi, sub_zero, smul_zero]

lemma coeff (k : ℕ) (hk : 1 ≤ k) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, w k y * ‖y‖⁻¹ =
      4 * Real.pi / Real.sqrt (2 * Real.pi) * ((1 - Real.cos (k * Real.pi)) / (k * Real.pi)) := by
  rw [radial' (fun y => w k y * ‖y‖⁻¹)
    (fun r : ℝ => Real.sin (k * Real.pi * r) / (Real.sqrt (2 * Real.pi) * r) * r⁻¹) (fun _ => rfl)]
  have hint : ∫ r in (0 : ℝ)..1,
      r ^ 2 * (Real.sin (k * Real.pi * r) / (Real.sqrt (2 * Real.pi) * r) * r⁻¹) =
      ∫ r in (0 : ℝ)..1, Real.sin (k * Real.pi * r) / Real.sqrt (2 * Real.pi) := by
    apply intervalIntegral.integral_congr
    intro r _
    by_cases hr : r = 0
    · simp [hr]
    · simp only
      field_simp
  rw [hint, intervalIntegral.integral_div, integral_sin_k k hk]
  ring

lemma ortho (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, w j x * w k x =
      if j = k then 1 else 0 := by
  rw [radial' (fun x => w j x * w k x)
    (fun r : ℝ => Real.sin (j * Real.pi * r) / (Real.sqrt (2 * Real.pi) * r) *
    (Real.sin (k * Real.pi * r) / (Real.sqrt (2 * Real.pi) * r))) (fun _ => rfl)]
  have hint : ∫ r in (0 : ℝ)..1, r ^ 2 *
      (Real.sin (j * Real.pi * r) / (Real.sqrt (2 * Real.pi) * r) *
        (Real.sin (k * Real.pi * r) / (Real.sqrt (2 * Real.pi) * r))) =
      ∫ r in (0 : ℝ)..1, (Real.cos (((j - k : ℤ) : ℝ) * Real.pi * r) -
        Real.cos (((j + k : ℤ) : ℝ) * Real.pi * r)) / (4 * Real.pi) := by
    apply intervalIntegral.integral_congr
    intro r _
    have hps : Real.cos (((j - k : ℤ) : ℝ) * Real.pi * r) -
        Real.cos (((j + k : ℤ) : ℝ) * Real.pi * r) =
        2 * (Real.sin (j * Real.pi * r) * Real.sin (k * Real.pi * r)) := by
      push_cast
      rw [show ((j : ℝ) - k) * Real.pi * r = j * Real.pi * r - k * Real.pi * r by ring,
        show ((j : ℝ) + k) * Real.pi * r = j * Real.pi * r + k * Real.pi * r by ring,
        Real.cos_sub, Real.cos_add]
      ring
    simp only
    rw [hps]
    by_cases hr : r = 0
    · simp [hr]
    · have h2 := sqrt_sq_two_pi
      have hrr : r ^ 2 / (r * r) = 1 := by
        rw [← sq]
        exact div_self (pow_ne_zero 2 hr)
      rw [show r ^ 2 * (Real.sin (j * Real.pi * r) / (Real.sqrt (2 * Real.pi) * r) *
          (Real.sin (k * Real.pi * r) / (Real.sqrt (2 * Real.pi) * r))) =
          Real.sin (j * Real.pi * r) * Real.sin (k * Real.pi * r) /
            (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) * (r ^ 2 / (r * r)) by ring,
        h2, hrr]
      ring
  have hi1 : IntervalIntegrable (fun r : ℝ => Real.cos (((j - k : ℤ) : ℝ) * Real.pi * r))
      volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun r : ℝ => Real.cos (((j + k : ℤ) : ℝ) * Real.pi * r))
      volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hjk2 : ((j : ℤ) + k) ≠ 0 := by omega
  rw [hint, intervalIntegral.integral_div, intervalIntegral.integral_sub hi1 hi2,
    integral_cos_int _ hjk2]
  split_ifs with h
  · subst h
    simp only [sub_self, Int.cast_zero, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one]
    field_simp
  · have hjk : ((j : ℤ) - k) ≠ 0 := by omega
    rw [integral_cos_int _ hjk]
    simp

/-! ## The partial sums -/

lemma term (k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) (hx0 : 0 < ‖x‖) :
    (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, w k y * ‖y‖⁻¹) * w k x =
      2 / (Real.pi * ‖x‖) * (Real.sin (k * (Real.pi * ‖x‖)) / k -
        Real.sin (k * (Real.pi * ‖x‖ + Real.pi)) / k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [w]
  rw [coeff k hk]
  have hsin : Real.sin (k * (Real.pi * ‖x‖ + Real.pi)) =
      Real.sin (k * Real.pi * ‖x‖) * Real.cos (k * Real.pi) := by
    rw [show (k : ℝ) * (Real.pi * ‖x‖ + Real.pi) = k * Real.pi * ‖x‖ + k * Real.pi by ring,
      Real.sin_add, Real.sin_nat_mul_pi]
    ring
  rw [hsin, show (k : ℝ) * (Real.pi * ‖x‖) = k * Real.pi * ‖x‖ by ring]
  have h2 := sqrt_sq_two_pi
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hpi := Real.pi_pos
  simp only [w]
  rw [show 4 * Real.pi / Real.sqrt (2 * Real.pi) * ((1 - Real.cos (k * Real.pi)) / (k * Real.pi)) *
      (Real.sin (k * Real.pi * ‖x‖) / (Real.sqrt (2 * Real.pi) * ‖x‖)) =
      4 * Real.pi * ((1 - Real.cos (k * Real.pi)) / (k * Real.pi)) * Real.sin (k * Real.pi * ‖x‖) /
        ((Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) * ‖x‖) by ring, h2]
  field_simp
  ring

lemma sum_Icc_eq (h : ℕ → ℝ) (h0 : h 0 = 0) (N : ℕ) :
    ∑ k ∈ Icc 1 N, h k = ∑ k ∈ range (N + 1), h k := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos N), h0, zero_add, zero_add,
    Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc]

end MO346445

open MO346445

theorem OMA.solution : type_of% @OMA.S_mo_346445.main := by
  refine ⟨fun j k hj hk => ortho j k hj hk, fun x hx0 hx1 => ?_⟩
  have hpi := Real.pi_pos
  have ht0 : 0 < Real.pi * ‖x‖ := by positivity
  have ht1 : Real.pi * ‖x‖ < Real.pi := by nlinarith
  have hs1 := saw ht0 (by linarith)
  have hs2 := saw (θ := Real.pi * ‖x‖ + Real.pi) (by positivity) (by linarith)
  have h1' := (tendsto_add_atTop_iff_nat 1).mpr hs1
  have h2' := (tendsto_add_atTop_iff_nat 1).mpr hs2
  have hlim := (h1'.sub h2').const_mul (2 / (Real.pi * ‖x‖))
  have hval : 2 / (Real.pi * ‖x‖) * ((Real.pi - Real.pi * ‖x‖) / 2 -
      (Real.pi - (Real.pi * ‖x‖ + Real.pi)) / 2) = ‖x‖⁻¹ := by
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr (fun N => ?_)
  rw [← sum_sub_distrib, mul_sum, ← sum_Icc_eq _ (by simp) N]
  exact (sum_congr rfl (fun k _ => term k x hx0)).symm
