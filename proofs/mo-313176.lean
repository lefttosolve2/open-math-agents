import OMAStatements.S_mo_313176
import Mathlib

open Set Filter MeasureTheory
open scoped Topology

namespace OMA.P_mo_313176

private noncomputable def f (t : ℝ) := Real.log t ^ 2
private noncomputable def F (t : ℝ) := Real.exp (f t)

private lemma f_diff {t : ℝ} (ht : 0 < t) :
    HasDerivAt f (2 * (Real.log t / t)) t := by
  convert (Real.hasDerivAt_log ht.ne').pow 2 using 1 <;> first | rfl | ring

private lemma f_curvature {t : ℝ} (ht : 0 < t) :
    deriv (deriv f) t = 2 * (1 - Real.log t) / t^2 := by
  have hd := ((Real.hasDerivAt_log ht.ne').div (hasDerivAt_id t) ht.ne').const_mul 2
  have h' : HasDerivAt (fun x => 2 * (Real.log x / x))
      (2 * (1 - Real.log t) / t^2) t := by
    convert hd using 1 <;> first | rfl | (simp only [id_eq]; field_simp <;> ring)
  apply (h'.congr_of_eventuallyEq ?_).deriv
  filter_upwards [lt_mem_nhds ht] with x hx
  exact (f_diff hx).deriv

private lemma F_cont {t : ℝ} (ht : 0 < t) : ContinuousAt F t :=
  Real.continuous_exp.continuousAt.comp (f_diff ht).continuousAt

private lemma F_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable F volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  intro x hx
  exact (F_cont (ha.trans_le hx.1)).continuousWithinAt

private lemma h_comparison {T c t : ℝ} (hT : 0 < T) (hc : c = Real.exp (1/8))
    (ht : c*T < t) (hmag : 1 / (1 - 1/c) < Real.exp (Real.log t / 2))
    (hmono : MonotoneOn F (Ici T)) :
    F (c*t) < ∫ x in T..t, F x := by
  have hc₁ : 1 < c := by rw [hc]; exact Real.one_lt_exp_iff.mpr (by norm_num)
  have hc₀ : 0 < c := zero_lt_one.trans hc₁
  have ht₀ : 0 < t := (mul_pos hc₀ hT).trans ht
  have hT' : T ≤ t / c := (le_div_iff₀ hc₀).mpr (by simpa only [mul_comm] using ht.le)
  have hlt : t / c ≤ t := div_le_self ht₀.le hc₁.le
  have h₁ : 0 ≤ ∫ x in T..t/c, F x :=
    intervalIntegral.integral_nonneg_of_forall hT' (fun _ => (Real.exp_pos _).le)
  have h₂ : (t - t/c) * F (t/c) ≤ ∫ x in (t/c)..t, F x := by
    have h := intervalIntegral.integral_mono_on hlt
      (intervalIntegrable_const (c := F (t/c)))
      (F_integrable (hT.trans_le hT') hlt)
      (fun x hx => hmono hT' (hT'.trans hx.1) hx.1)
    simpa [intervalIntegral.integral_const] using h
  have hH : (t - t/c) * F (t/c) ≤ ∫ x in T..t, F x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (F_integrable hT hT') (F_integrable (hT.trans_le hT') hlt)]
    linarith
  have hFc : F (c*t) = Real.exp (Real.log t / 2) * F (t/c) := by
    unfold F f
    rw [← Real.exp_add, Real.log_mul hc₀.ne' ht₀.ne', Real.log_div ht₀.ne' hc₀.ne',
      hc, Real.log_exp]
    congr 1
    ring
  have hs : Real.exp (Real.log t / 2)^2 = t := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, show (2 : ℝ) * (Real.log t / 2) = Real.log t by ring,
      Real.exp_log ht₀]
  have hd : 0 < 1 - 1/c := sub_pos.mpr ((div_lt_one hc₀).mpr hc₁)
  have hscale : Real.exp (Real.log t / 2) < t - t/c := by
    have ha := (div_lt_iff₀ hd).mp hmag
    have hm := mul_lt_mul_of_pos_right ha (Real.exp_pos (Real.log t / 2))
    rw [one_mul, mul_right_comm, ← pow_two, hs] at hm
    convert hm using 1 <;> first | rfl | ring
  rw [hFc]
  exact (mul_lt_mul_of_pos_right hscale (Real.exp_pos _)).trans_le hH

end OMA.P_mo_313176

open OMA.P_mo_313176

theorem OMA.solution : type_of% @OMA.S_mo_313176.main := by
  let T := Real.exp 1
  let c := Real.exp (1/8)
  let H (t : ℝ) := ∫ x in T..t, F x
  have hT : 0 < T := Real.exp_pos _
  have hc : 1 < c := Real.one_lt_exp_iff.mpr (by norm_num)
  have hf' (t : ℝ) (ht : T < t) : 0 < deriv f t := by
    have ht₀ := hT.trans ht
    rw [(f_diff ht₀).deriv]
    have hl := Real.strictMonoOn_log hT ht₀ ht
    have hlog : Real.log T = 1 := Real.log_exp _
    rw [hlog] at hl
    positivity
  have hf'' : StrictConcaveOn ℝ (Ioi T) f := by
    apply strictConcaveOn_of_deriv2_neg' (convex_Ioi T)
    · exact fun t ht => (f_diff (hT.trans ht)).continuousAt.continuousWithinAt
    · intro t ht
      change deriv (deriv f) t < 0
      rw [f_curvature (hT.trans ht)]
      have hl := Real.strictMonoOn_log hT (hT.trans ht) ht
      have hlog : Real.log T = 1 := Real.log_exp _
      rw [hlog] at hl
      exact div_neg_of_neg_of_pos (by linarith) (pow_pos (hT.trans ht) _)
  have himp : Tendsto (deriv f) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h' : Tendsto (fun t : ℝ => 2 * (Real.log t / t)) atTop (𝓝 0) := by
      simpa using h.const_mul (2 : ℝ)
    apply h'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (f_diff ht).deriv.symm
  have himp' : Tendsto (fun t => t * deriv f t) atTop atTop := by
    apply (Real.tendsto_log_atTop.const_mul_atTop (by norm_num : 0 < (2 : ℝ))).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [(f_diff ht).deriv]
    field_simp
  have hH (t : ℝ) (ht : T < t) : HasDerivAt H (F t) t := by
    apply intervalIntegral.integral_hasDerivAt_right (F_integrable hT ht.le) _
      (F_cont (hT.trans ht))
    exact (Real.measurable_exp.comp (Real.measurable_log.pow_const 2)).stronglyMeasurable.stronglyMeasurableAtFilter
  have hfmono : StrictMonoOn f (Ioi T) :=
    strictMonoOn_of_deriv_pos (convex_Ioi T)
      (fun t ht => (f_diff (hT.trans ht)).continuousAt.continuousWithinAt)
      (by simpa using hf')
  have hFmono : StrictMonoOn F (Ioi T) :=
    fun x hx y hy hxy => Real.exp_lt_exp.mpr (hfmono hx hy hxy)
  have hFmono' : MonotoneOn F (Ici T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici T)
    · exact fun t ht => (F_cont (hT.trans_le ht)).continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact ((f_diff (hT.trans ht)).exp).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      change 0 ≤ deriv (fun x => Real.exp (f x)) t
      rw [((f_diff (hT.trans ht)).exp).deriv]
      exact mul_nonneg (Real.exp_pos _).le (by simpa [(f_diff (hT.trans ht)).deriv] using (hf' t ht).le)
  have hHmono : StrictMonoOn H (Ioi T) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi T)
    · exact fun t ht => (hH t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      rw [(hH t ht).deriv]
      exact Real.exp_pos _
  have hFtop : Tendsto F atTop atTop := by
    apply Real.tendsto_exp_atTop.comp
    refine tendsto_atTop_mono' _ ?_ Real.tendsto_log_atTop
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx
    exact le_self_pow₀ hx (by decide)
  have hcompare : ∀ᶠ t in atTop, F (c*t) < H t := by
    have hinner := (Real.tendsto_log_atTop.atTop_div_const (by norm_num : 0 < (2 : ℝ)))
    have htending := Real.tendsto_exp_atTop.comp hinner
    filter_upwards [eventually_gt_atTop (c*T),
      htending.eventually_gt_atTop (1 / (1 - 1/c))] with t ht hm
    exact h_comparison hT rfl ht hm hFmono'
  have hHtop : Tendsto H atTop atTop :=
    tendsto_atTop_mono' _ (hcompare.mono fun _ hx => hx.le)
      (hFtop.comp (tendsto_id.const_mul_atTop (zero_lt_one.trans hc)))
  exact ⟨T, c, f, H, hT, hc, hf'', hf', himp, himp', hH, hFmono, hHmono, hFtop, hHtop, hcompare⟩
