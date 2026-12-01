import OMAStatements.S_mo_351975

-- Problem: summation of oscillating functions
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_351975.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open Real MeasureTheory Filter Set
open scoped BigOperators Topology Interval

namespace MO351975

noncomputable def kernel (N : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, Real.cos ((n : ℝ) * t)

lemma kernel_cont (N : ℕ) : Continuous (kernel N) := by
  unfold kernel
  fun_prop

lemma kernel_identity (N : ℕ) (t : ℝ) :
    2 * sin (t/2) * kernel N t =
      sin (t/2) + sin (((N : ℝ) - 1/2) * t) := by
  induction N with
  | zero =>
    simp only [kernel, Finset.range_zero, Finset.sum_empty, mul_zero, Nat.cast_zero, zero_sub]
    rw [show -(1/2 : ℝ) * t = -(t/2) by ring, Real.sin_neg, add_neg_cancel]
  | succ N ih =>
    rw [show kernel (N+1) t = kernel N t + cos ((N : ℝ)*t) by
      simp [kernel, Finset.sum_range_succ] ]
    rw [mul_add, ih, Nat.cast_succ]
    rw [show (((N : ℝ) + 1) - 1/2)*t = (N : ℝ)*t + t/2 by ring,
      show ((N : ℝ) - 1/2)*t = (N : ℝ)*t - t/2 by ring,
      Real.sin_add, Real.sin_sub]
    ring

noncomputable def density (t : ℝ) : ℝ := (√(1 - t^2))⁻¹
noncomputable def remainder (t : ℝ) : ℝ := (density t - 1) / sin (t/2)

lemma density_zero {t : ℝ} (ht : 1 ≤ t) : density t = 0 := by
  have h : 1 - t^2 ≤ 0 := by nlinarith [sq_nonneg (t-1)]
  simp [density, Real.sqrt_eq_zero_of_nonpos h]

lemma density_int : IntervalIntegrable density volume 0 π := by
  have h₁ : IntervalIntegrable density volume 0 1 := by
    have hsub : [[(0:ℝ),1]] ⊆ [[(-1:ℝ),1]] := by
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1), uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
      exact Icc_subset_Icc (by norm_num) le_rfl
    change IntervalIntegrable (fun x : ℝ => (√(1 - x^2))⁻¹) volume 0 1
    simpa only [Real.sqrt_inv] using
      Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv.mono_set hsub
  have hπ : 1 ≤ π := by linarith [Real.pi_gt_three]
  have h₂ : IntervalIntegrable density volume 1 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hπ]
    exact (integrableOn_zero.congr_fun (fun t ht => (density_zero ht.1.le).symm) measurableSet_Ioc)
  exact h₁.trans h₂

lemma remainder_bound {t : ℝ} (ht : 0 < t) (htπ : t ≤ π) :
    |remainder t| ≤ π * (density t + 1) := by
  have hp := Real.pi_pos
  have hs : 0 < sin (t/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc := Real.mul_le_sin (x := t/2) (by linarith) (by linarith)
  have hchord : t ≤ π * sin (t/2) := by
    calc t = π * (2/π*(t/2)) := by field_simp
         _ ≤ π * sin (t/2) := mul_le_mul_of_nonneg_left hc hp.le
  by_cases h : t < 1
  · let s := √(1-t^2)
    have hrad : 0 < 1-t^2 := by nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1+t by linarith)]
    have hspos : 0 < s := Real.sqrt_pos.2 hrad
    have hsq : s^2 = 1-t^2 := Real.sq_sqrt hrad.le
    have hsle : s ≤ 1 := by nlinarith
    change |(s⁻¹-1)/sin (t/2)| ≤ π*(s⁻¹+1)
    have hi : 1 ≤ s⁻¹ := (one_le_inv₀ hspos).2 hsle
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hi) hs.le), div_le_iff₀ hs]
    have ht2 : t^2 ≤ t := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr h.le)]
    have hs2 : s^2 ≤ s := by nlinarith [mul_nonneg hspos.le (sub_nonneg.mpr hsle)]
    have hz : 1-s ≤ π * sin (t/2) := by nlinarith
    have hb : 1-s ≤ π*(1+s)*sin (t/2) := by
      nlinarith [mul_nonneg (mul_nonneg hp.le hspos.le) hs.le]
    apply (mul_le_mul_iff_left₀ hspos).mp
    calc (s⁻¹ - 1) * s = 1 - s := by field_simp [hspos.ne']
         _ ≤ π*(1+s)*sin (t/2) := hb
         _ = (π*(s⁻¹+1)*sin (t/2)) * s := by field_simp [hspos.ne']
  · rw [remainder, density_zero (le_of_not_gt h)]
    simp only [zero_sub, neg_div, abs_neg, abs_div, abs_one, abs_of_pos hs, zero_add, mul_one]
    exact (div_le_iff₀ hs).2 (le_trans (le_of_not_gt h) hchord)

lemma remainder_int : IntervalIntegrable remainder volume 0 π := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
  have hb : IntervalIntegrable (fun t => π*(density t + 1)) volume 0 π :=
    (density_int.add (intervalIntegrable_const (c := (1:ℝ)))).const_mul π
  apply hb.1.mono'
  · exact (show Measurable remainder by unfold remainder density; fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa [Real.norm_eq_abs] using remainder_bound ht.1 ht.2

lemma density_formula (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ θ in (0:ℝ)..π, f (sin θ)) = 2 * ∫ t in (0:ℝ)..π, density t * f t := by
  have hc : Continuous (fun t => f (sin t)) := hf.comp Real.continuous_sin
  have hsym : (∫ θ in π/2..π, f (sin θ)) = ∫ θ in (0:ℝ)..π/2, f (sin θ) := by
    calc _ = ∫ θ in π/2..π, (fun u => f (sin u)) (π - θ) := by
               simp only [Real.sin_pi_sub]
         _ = ∫ θ in π-π..π-π/2, f (sin θ) := by
               exact intervalIntegral.integral_comp_sub_left (fun u : ℝ => f (sin u)) π
         _ = _ := by rw [sub_self, show π-π/2 = π/2 by ring]
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0:ℝ)) (b := 1) (f := Real.arcsin) (f' := density)
    (g := fun θ => f (sin θ)) Real.continuous_arcsin.continuousOn
    (fun x hx => by
      have hx' : 0 < x ∧ x < 1 := by norm_num at hx; exact hx
      simpa [density, one_div] using Real.hasDerivAt_arcsin (by linarith : x ≠ -1) (by linarith : x ≠ 1))
    (fun x _ => by unfold density; positivity)
  have heq : (∫ t in (0:ℝ)..1, density t * f t) = ∫ θ in (0:ℝ)..π/2, f (sin θ) := by
    simp only [Real.arcsin_zero, Real.arcsin_one] at hsub
    refine Eq.trans ?_ hsub
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : 0 ≤ x ∧ x ≤ 1 := by simpa using hx
    simp [Function.comp_apply, Real.sin_arcsin (by linarith : -1 ≤ x) hx'.2, mul_comm]
  have hπ : 1 ≤ π := by linarith [Real.pi_gt_three]
  have hd := density_int.mul_continuousOn hf.continuousOn
  have hzero : (∫ t in 1..π, density t * f t) = 0 := by
    calc _ = ∫ _ in (1:ℝ)..π, (0:ℝ) := by
               apply intervalIntegral.integral_congr
               intro x hx
               rw [uIcc_of_le hπ] at hx
               simp [density_zero hx.1]
         _ = 0 := by simp
  have hext : (∫ t in (0:ℝ)..1, density t * f t) = ∫ t in (0:ℝ)..π, density t * f t := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hd.mono_set (show [[(0:ℝ),1]] ⊆ [[(0:ℝ),π]] by
        rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1), uIcc_of_le Real.pi_pos.le]; exact Icc_subset_Icc le_rfl hπ))
      (hd.mono_set (show [[(1:ℝ),π]] ⊆ [[(0:ℝ),π]] by
        simpa [uIcc_of_le hπ, uIcc_of_le Real.pi_pos.le] using
          Icc_subset_Icc (by norm_num : (0:ℝ)≤1) (le_refl π)))
    simpa only [hzero, add_zero] using hsplit
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (0:ℝ) (π/2)) (hc.intervalIntegrable (π/2) π), hsym, ← heq, hext, two_mul]

lemma kernel_mass (N : ℕ) : (∫ t in (0:ℝ)..π, kernel (N+1) t) = π := by
  induction N with
  | zero => simp [kernel]
  | succ N ih =>
    have hsucc : kernel (N+1+1) = fun t => kernel (N+1) t + cos (((N+1:ℕ):ℝ)*t) := by
      funext t
      simp only [kernel, Finset.sum_range_succ]
    have hn : ((N+1:ℕ):ℝ) ≠ 0 := by positivity
    have hc : (∫ t in (0:ℝ)..π, cos (((N+1:ℕ):ℝ)*t)) = 0 := by
      rw [intervalIntegral.integral_comp_mul_left _ hn]
      rw [mul_zero, integral_cos, Real.sin_nat_mul_pi, Real.sin_zero, sub_zero, smul_zero]
    rw [hsucc, intervalIntegral.integral_add ((kernel_cont _).intervalIntegrable _ _)
      ((show Continuous (fun t : ℝ => cos (((N+1:ℕ):ℝ)*t)) by fun_prop).intervalIntegrable _ _),
      hc, add_zero, ih]

lemma partial_density (N : ℕ) :
    (∑ n ∈ Finset.range N, OMA.S_mo_351975.J0 (n:ℝ)) =
      (2/π)*(∫ t in (0:ℝ)..π, density t * kernel N t) := by
  simp only [OMA.S_mo_351975.J0, ← Finset.mul_sum]
  rw [← intervalIntegral.integral_finsetSum]
  · change (1/π) * (∫ θ in (0:ℝ)..π, kernel N (sin θ)) = _
    rw [density_formula _ (kernel_cont _)]
    ring
  · intro n hn
    exact (show Continuous (fun θ : ℝ => cos ((n:ℝ)*sin θ)) by fun_prop).intervalIntegrable _ _

lemma split_kernel (N : ℕ) :
    (∫ t in (0:ℝ)..π, density t * kernel N t) =
       (∫ t in (0:ℝ)..π, kernel N t) + (∫ t in (0:ℝ)..π, density t - 1)/2 +
         (∫ t in (0:ℝ)..π, remainder t * sin (((N:ℝ)-1/2)*t))/2 := by
  let osc := fun t : ℝ => remainder t * sin (((N:ℝ)-1/2)*t)
  have ha := density_int.sub (intervalIntegrable_const (c := (1:ℝ)))
  have hb : IntervalIntegrable osc volume 0 π := remainder_int.mul_continuousOn
    (show Continuous (fun t : ℝ => sin (((N:ℝ)-1/2)*t)) by fun_prop).continuousOn
  have hK : IntervalIntegrable (kernel N) volume 0 π := (kernel_cont N).intervalIntegrable (0:ℝ) π
  calc _ = ∫ t in (0:ℝ)..π, (kernel N t + (density t-1)/2) + osc t/2 := by
            apply intervalIntegral.integral_congr
            intro t ht
            rw [uIcc_of_le Real.pi_pos.le] at ht
            rcases ht.1.eq_or_lt with h | h
            · subst t
              simp [density, remainder, osc]
            · have hs : sin (t/2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.2, Real.pi_pos])).ne'
              have hk := kernel_identity N t
              dsimp only [osc, remainder]
              rw [show sin (((N:ℝ)-1/2)*t) = 2*sin (t/2)*kernel N t - sin (t/2) by linarith]
              field_simp [hs]
              ring
       _ = _ := by
            rw [intervalIntegral.integral_add (hK.add (ha.div_const 2)) (hb.div_const 2),
              intervalIntegral.integral_add hK (ha.div_const 2)]
            simp only [intervalIntegral.integral_div, osc]

lemma density_mass : (∫ t in (0:ℝ)..π, density t) = π/2 := by
  have h := density_formula (fun _ => (1:ℝ)) continuous_const
  simp at h
  linarith

lemma partial_formula {N : ℕ} (hN : 0 < N) :
    (∑ n ∈ Finset.range N, OMA.S_mo_351975.J0 (n:ℝ)) =
      3/2 + (1/π)*(∫ t in (0:ℝ)..π, remainder t * sin (((N:ℝ)-1/2)*t)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [partial_density, split_kernel, kernel_mass, intervalIntegral.integral_sub density_int intervalIntegrable_const,
    density_mass]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  field_simp [Real.pi_pos.ne']
  ring

end MO351975

open Filter MeasureTheory Real Set
open scoped Topology FourierTransform

namespace MO351975

lemma sine_vanish (h : ℝ → ℝ) (hh : IntervalIntegrable h volume 0 π) :
    Tendsto (fun N : ℕ => ∫ t in (0 : ℝ)..π, h t * sin (((N : ℝ) - 1 / 2) * t))
      atTop (𝓝 0) := by
  let s := Ioc (0 : ℝ) π
  let g : ℝ → ℂ := s.indicator (fun t => (h t : ℂ))
  have hg : Integrable g := by
    apply (integrable_indicator_iff measurableSet_Ioc).2
    exact (hh.1.ofReal)
  let w : ℕ → ℝ := fun N => ((N : ℝ) - 1 / 2) / (2 * π)
  have hw : Tendsto w atTop atTop := by
    dsimp [w]
    apply Filter.Tendsto.atTop_div_const (by positivity)
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_atTop.1
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
      (b + 1 / 2)] with n hn
    linarith
  have hw' : Tendsto w atTop (cocompact ℝ) := hw.mono_right atTop_le_cocompact
  have hlim := (Real.tendsto_integral_exp_smul_cocompact g).comp hw'
  have him := (Complex.continuous_im.tendsto 0).comp hlim
  have heq (N : ℕ) :
      (∫ t : ℝ, 𝐞 (-(t * w N)) • g t).im =
        -(∫ t in (0 : ℝ)..π, h t * sin (((N : ℝ) - 1 / 2) * t)) := by
    have hint : Integrable (fun t : ℝ => 𝐞 (-(t * w N)) • g t) := by
      simpa only [Real.inner_apply] using (Real.fourierIntegral_convergent_iff (w N)).2 hg
    change RCLike.im (∫ t : ℝ, 𝐞 (-(t * w N)) • g t) = _
    rw [← integral_im hint, intervalIntegral.integral_of_le pi_pos.le, ← integral_neg,
      ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ s
    · have hp : Real.pi ≠ 0 := Real.pi_ne_zero
      have ha : 2 * π * (-(t * w N)) = -(((N : ℝ) - 1 / 2) * t) := by
        dsimp [w]
        field_simp
      change t ∈ Ioc (0 : ℝ) π at ht
      simp only [g, s, indicator_of_mem ht, Circle.smul_def, Real.fourierChar_apply, ha,
        smul_eq_mul, RCLike.im_eq_complex_im]
      simp [Complex.mul_im, mul_comm]
      have he : -(Complex.I * ((t : ℂ) * ((N : ℂ) - 2⁻¹))) =
          ((-(t * ((N : ℝ) - 2⁻¹)) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [he, Complex.exp_ofReal_mul_I_im, sin_neg, mul_neg]
    · change t ∉ Ioc (0 : ℝ) π at ht
      simp [g, s, ht]
  have hn := him.neg
  simpa only [Function.comp_apply, heq, neg_neg, Complex.zero_im, neg_zero] using hn

end MO351975

theorem OMA.solution : type_of% @OMA.S_mo_351975.main := by
  refine ⟨(3/2 : ℝ), ?_⟩
  have h := ((MO351975.sine_vanish _ MO351975.remainder_int).const_mul (1/Real.pi)).const_add (3/2 : ℝ)
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [Filter.eventually_gt_atTop (0:ℕ)] with N hN
  exact (MO351975.partial_formula hN).symm
