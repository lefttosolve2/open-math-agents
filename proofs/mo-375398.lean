import OMAStatements.S_mo_375398
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.S_mo_375398

open Filter MeasureTheory Set
open scoped Topology

private theorem iteratedCircle_eq_deriv (n : ℕ) (r : ℕ → ℝ)
    (hr : ∀ j < n, 0 < r j) {f : ℂ → ℂ} (hf : ContDiff ℂ ⊤ f) :
    iteratedCircle r n f = iteratedDeriv n f := by
  induction n with
  | zero => simp [iteratedCircle]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    funext s
    have hd : Differentiable ℂ (iteratedDeriv n f) :=
      hf.differentiable_iteratedDeriv n (by simp)
    have hd' : Differentiable ℂ (fun z => iteratedDeriv n f (s + z)) :=
      hd.comp (by fun_prop)
    have hc := hd'.differentiableOn.deriv_eq_smul_circleIntegral
      (c := (0 : ℂ)) (R := r n) (hr n (Nat.lt_succ_self n))
    simp only [sub_zero, one_div, smul_eq_mul, deriv_comp_const_add, add_zero] at hc
    rw [iteratedCircle, ih (fun j hj => hr j (Nat.lt_succ_of_lt hj))]
    have h :
        (fun z => iteratedDeriv n f (s + z) / z ^ 2) =
          (fun z => (z ^ 2)⁻¹ * iteratedDeriv n f (s + z)) := by
      funext z
      rw [div_eq_mul_inv, mul_comm]
    rw [h, hc]
    exact mul_div_cancel_left₀ _ Complex.two_pi_I_ne_zero

private theorem contourIntegral_eq_factorial (n : ℕ) (r : ℕ → ℝ)
    (hr : ∀ j < n, 0 < r j) :
    contourIntegral n r = (n.factorial : ℂ) := by
  unfold contourIntegral
  rw [iteratedCircle_eq_deriv n r hr (by fun_prop), iteratedDeriv_fun_pow_zero]
  simp

private theorem planarMoment_eq_factorial (n : ℕ) :
    planarMoment n = (n.factorial : ℝ) := by
  have h := Complex.integral_rpow_mul_exp_neg_rpow
    (p := 2) (q := ((2 * n : ℕ) : ℝ)) (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) (2 * n); linarith)
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  have harg : (((2 * n : ℕ) : ℝ) + 2) / 2 = (n : ℝ) + 1 := by
    push_cast
    ring
  rw [harg, Real.Gamma_nat_eq_factorial] at h
  unfold planarMoment
  rw [h]
  field_simp [Real.pi_ne_zero]

private theorem angularWeight_integral : ∫ θ : ℝ, angularWeight θ = 2 := by
  unfold angularWeight
  rw [integral_indicator measurableSet_Ioo, integral_const]
  rw [MeasureTheory.measureReal_restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
  simp only [smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

private noncomputable def radialDensity (n : ℕ) (r : ℝ) : ℝ :=
  r * (r ^ (2 * n) * Real.exp (-r ^ 2))

private theorem planarMoment_polar (n : ℕ) :
    planarMoment n = 2 * ∫ r in Ioi (0 : ℝ), radialDensity n r := by
  unfold planarMoment
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  simp only [Complex.norm_polarCoord_symm, smul_eq_mul]
  have h : (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 * (|p.1| ^ (2 * n) * Real.exp (-|p.1| ^ 2))) =
      (∫ r in Ioi (0 : ℝ), radialDensity n r) * (∫ θ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
    rw [← setIntegral_prod_mul, Measure.volume_eq_prod]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    intro p hp
    have hp' : 0 < p.1 := hp.1
    change p.1 * (|p.1| ^ (2 * n) * Real.exp (-|p.1| ^ 2)) = radialDensity n p.1 * 1
    rw [abs_of_pos hp']
    simp [radialDensity]
  rw [h, integral_const, MeasureTheory.measureReal_restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
  simp only [smul_eq_mul, mul_one]
  field_simp [Real.pi_ne_zero]
  ring

private theorem radialDensity_shift (n : ℕ) (hn : 0 < n) (x : ℝ) :
    (Ioi (0 : ℝ)).indicator (radialDensity n) (Real.sqrt n + x) =
      saddleScale n * radialKernel n x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hs2 : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt hn'.le
  by_cases hx : -Real.sqrt n < x
  · have hr : 0 < Real.sqrt n + x := by linarith
    let t := 1 + x / Real.sqrt n
    have hshift : Real.sqrt n + x = Real.sqrt n * t := by
      dsimp [t]
      field_simp [hs.ne']
    have ht : 0 < t := pos_of_mul_pos_right (hshift ▸ hr) hs.le
    have hp : (Real.sqrt n + x) ^ (2 * n) =
        (n : ℝ) ^ n * Real.exp (2 * (n : ℝ) * Real.log t) := by
      have he : 2 * (n : ℝ) * Real.log t = ((2 * n : ℕ) : ℝ) * Real.log t := by
        push_cast
        ring
      rw [hshift, mul_pow, pow_mul, hs2, he, Real.exp_nat_mul, Real.exp_log ht]
    have he : -(Real.sqrt n + x) ^ 2 + 2 * (n : ℝ) * Real.log t =
        -(n : ℝ) + (-x ^ 2 - 2 * (n : ℝ) * (x / Real.sqrt n - Real.log t)) := by
      have he' : (n : ℝ) * (x / Real.sqrt n) = Real.sqrt n * x := by
        rw [← mul_div_assoc, div_eq_iff hs.ne']
        calc
          (n : ℝ) * x = (Real.sqrt n) ^ 2 * x := by rw [hs2]
          _ = Real.sqrt n * x * Real.sqrt n := by ring
      linear_combination 2 * he' - hs2
    have hbase : ((n : ℝ) / Real.exp 1) ^ n = (n : ℝ) ^ n * Real.exp (-(n : ℝ)) := by
      rw [div_pow, Real.exp_one_pow, Real.exp_neg, div_eq_mul_inv]
    rw [Set.indicator_of_mem (show Real.sqrt n + x ∈ Ioi (0 : ℝ) from hr),
      radialKernel, Set.indicator_of_mem (show x ∈ Ioi (-Real.sqrt n) from hx), saddleScale,
      radialDensity, hp, hbase]
    change (Real.sqrt n + x) *
        ((n : ℝ) ^ n * Real.exp (2 * (n : ℝ) * Real.log t) *
          Real.exp (-(Real.sqrt n + x) ^ 2)) =
      (Real.sqrt n * ((n : ℝ) ^ n * Real.exp (-(n : ℝ)))) *
        (t * Real.exp (-x ^ 2 - 2 * (n : ℝ) * (x / Real.sqrt n - Real.log t)))
    calc
      _ = (Real.sqrt n + x) * (n : ℝ) ^ n *
          Real.exp (-(Real.sqrt n + x) ^ 2 + 2 * (n : ℝ) * Real.log t) := by
        rw [Real.exp_add]
        ring
      _ = _ := by
        rw [he, Real.exp_add]
        nth_rw 1 [hshift]
        ring
  · rw [Set.indicator_of_notMem (show Real.sqrt n + x ∉ Ioi (0 : ℝ) by
        simpa [mem_Ioi, not_lt] using (show Real.sqrt n + x ≤ 0 by linarith)),
      radialKernel, Set.indicator_of_notMem (show x ∉ Ioi (-Real.sqrt n) from hx), mul_zero]

private theorem planarMoment_rescale (n : ℕ) (hn : 0 < n) :
    planarMoment n = saddleScale n * ∫ p : ℝ × ℝ, saddleKernel n p := by
  rw [planarMoment_polar, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self ((Ioi (0 : ℝ)).indicator (radialDensity n)) (Real.sqrt n)]
  simp_rw [radialDensity_shift n hn, integral_const_mul, saddleKernel, Measure.volume_eq_prod,
    integral_prod_mul, angularWeight_integral]
  ring

/-- The quadratic term of the logarithm on the scale of the saddle. -/
private theorem logarithm_tendsto (x : ℝ) :
    Tendsto (fun n : ℕ => (2 : ℝ) * n *
      (x / Real.sqrt n - Real.log (1 + x / Real.sqrt n))) atTop (𝓝 (x ^ 2)) := by
  let u : ℕ → ℝ := fun n => x / Real.sqrt n
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto u atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs
  have hua : Tendsto (fun n => |u n|) atTop (𝓝 0) := by
    simpa using hu.abs
  have hdiv : Tendsto (fun n => |u n| / (1 - |u n|)) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun y : ℝ => y / (1 - y)) 0 := by
      fun_prop (disch := norm_num)
    have h := hc.tendsto.comp hua
    change Tendsto (fun n => |u n| / (1 - |u n|)) atTop (𝓝 ((0 : ℝ) / (1 - 0))) at h
    simpa only [zero_div] using h
  have hm : Tendsto (fun n => 2 * |x| ^ 2 * (|u n| / (1 - |u n|))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdiv.const_mul (2 * |x| ^ 2)
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hm
  filter_upwards [hua.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop (1 : ℕ)]
    with n hsmall hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsq : (n : ℝ) * u n ^ 2 = x ^ 2 := by
    dsimp [u]
    rw [div_pow, Real.sq_sqrt hn'.le]
    field_simp [hn'.ne']
  have hbound :
      |Real.log (1 + u n) - u n + u n ^ 2 / 2| ≤ |u n| ^ 3 / (1 - |u n|) := by
    have h := Real.abs_log_sub_add_sum_range_le (x := -u n) (by simpa using hsmall) 2
    simp only [abs_neg] at h
    convert h using 2
    norm_num [Finset.sum_range_succ]
    ring
  have he : 2 * (n : ℝ) * (u n - Real.log (1 + u n)) - x ^ 2 =
      -(2 * (n : ℝ) * (Real.log (1 + u n) - u n + u n ^ 2 / 2)) := by
    linear_combination hsq
  have hsq' : (n : ℝ) * |u n| ^ 2 = |x| ^ 2 := by
    simpa only [sq_abs] using hsq
  change ‖2 * (n : ℝ) * (u n - Real.log (1 + u n)) - x ^ 2‖ ≤ _
  rw [Real.norm_eq_abs, he, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * (n : ℝ))]
  calc
    _ ≤ 2 * (n : ℝ) * (|u n| ^ 3 / (1 - |u n|)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by
      rw [show 2 * (n : ℝ) * (|u n| ^ 3 / (1 - |u n|)) =
        2 * ((n : ℝ) * |u n| ^ 2) * (|u n| / (1 - |u n|)) by ring, hsq']

private theorem radialKernel_pointwise (x : ℝ) :
    Tendsto (fun n => radialKernel n x) atTop (𝓝 (Real.exp (-(2 : ℝ) * x ^ 2))) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => x / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  have he : Tendsto (fun n : ℕ => -x ^ 2 -
      2 * (n : ℝ) * (x / Real.sqrt n - Real.log (1 + x / Real.sqrt n))) atTop
      (𝓝 (-(2 : ℝ) * x ^ 2)) := by
    convert tendsto_const_nhds.sub (logarithm_tendsto x) using 2
    ring
  have h := (hu.const_add (1 : ℝ)).mul (Real.continuous_exp.continuousAt.tendsto.comp he)
  simp only [add_zero, one_mul] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_atTop.1 hs) (1 - x)] with n hn
  have hdom : x ∈ Ioi (-Real.sqrt n) := by
    change -Real.sqrt n < x
    linarith
  rw [radialKernel, Set.indicator_of_mem hdom]
  rfl

private noncomputable def gaussianBound (x : ℝ) : ℝ :=
  (1 + |x|) * Real.exp (-x ^ 2)

private theorem gaussianBound_integrable : Integrable gaussianBound := by
  have h₁ := integrable_exp_neg_mul_sq (b := 1) (by norm_num)
  have h₂ := (integrable_mul_exp_neg_mul_sq (b := 1) (by norm_num)).abs
  unfold gaussianBound
  simpa [add_mul, Pi.add_def, abs_mul, abs_of_pos (Real.exp_pos _)] using h₁.add h₂

private theorem radialKernel_bound (n : ℕ) (x : ℝ) :
    ‖radialKernel n x‖ ≤ gaussianBound x := by
  by_cases hx : x ∈ Ioi (-Real.sqrt n)
  · rw [radialKernel, Set.indicator_of_mem hx, gaussianBound]
    by_cases hn : n = 0
    · simp [hn, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show 1 ≤ 1 + |x| by linarith [abs_nonneg x]) (Real.exp_pos (-x ^ 2)).le
    · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hs : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hn'
      have hs' : 0 < Real.sqrt n := lt_of_lt_of_le zero_lt_one hs
      have hx' : 0 < 1 + x / Real.sqrt n := by
        have h : (-1 : ℝ) < x / Real.sqrt n := by
          rw [lt_div_iff₀ hs', neg_one_mul]
          exact hx
        linarith
      have hlog : 0 ≤ x / Real.sqrt n - Real.log (1 + x / Real.sqrt n) := by
        linarith [Real.log_le_sub_one_of_pos hx']
      have ha : 1 + x / Real.sqrt n ≤ 1 + |x| := by
        rw [add_le_add_iff_left, div_le_iff₀ hs']
        exact (le_abs_self x).trans (le_mul_of_one_le_right (abs_nonneg x) hs)
      have hb : Real.exp (-x ^ 2 - 2 * (n : ℝ) *
          (x / Real.sqrt n - Real.log (1 + x / Real.sqrt n))) ≤ Real.exp (-x ^ 2) := by
        apply Real.exp_le_exp.mpr
        exact sub_le_self _ (by positivity)
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos hx' (Real.exp_pos _))]
      exact mul_le_mul ha hb (Real.exp_pos _).le (by positivity)
  · rw [radialKernel, Set.indicator_of_notMem hx, norm_zero, gaussianBound]
    positivity

private theorem radialKernel_integral_tendsto :
    Tendsto (fun n => ∫ x : ℝ, radialKernel n x) atTop (𝓝 (Real.sqrt (Real.pi / 2))) := by
  rw [← integral_gaussian (2 : ℝ)]
  apply tendsto_integral_of_dominated_convergence gaussianBound
  · intro n
    apply Measurable.aestronglyMeasurable
    unfold radialKernel
    exact Measurable.indicator (by fun_prop) measurableSet_Ioi
  · exact gaussianBound_integrable
  · intro n
    exact ae_of_all _ (radialKernel_bound n)
  · exact ae_of_all _ radialKernel_pointwise

private theorem saddleKernel_integral_tendsto :
    Tendsto (fun n => ∫ p : ℝ × ℝ, saddleKernel n p) atTop (𝓝 (Real.sqrt (2 * Real.pi))) := by
  simp only [saddleKernel, Measure.volume_eq_prod, integral_prod_mul, angularWeight_integral]
  have h : Real.sqrt (Real.pi / 2) * 2 = Real.sqrt (2 * Real.pi) := by
    rw [show 2 * Real.pi = (Real.pi / 2) * (2 : ℝ) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [← h]
  exact radialKernel_integral_tendsto.mul_const 2

private theorem contourIntegral_eq_planar (n : ℕ) (r : ℕ → ℝ)
    (hr : ∀ j < n, 0 < r j) :
    contourIntegral n r = (planarMoment n : ℂ) := by
  rw [contourIntegral_eq_factorial n r hr, planarMoment_eq_factorial n]
  norm_cast

end OMA.S_mo_375398

open OMA.S_mo_375398 Filter MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_375398.main := by
  refine ⟨contourIntegral_eq_planar, planarMoment_rescale, ?_,
    saddleKernel_integral_tendsto, ?_⟩
  · intro p
    exact (radialKernel_pointwise p.1).mul_const (angularWeight p.2)
  · intro r hr
    have hc : 0 < Real.sqrt (2 * Real.pi) := by positivity
    have h := saddleKernel_integral_tendsto.div_const (Real.sqrt (2 * Real.pi))
    rw [div_self hc.ne'] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 0 < n := by omega
    have hn'' : (0 : ℝ) < n := by exact_mod_cast hn'
    change (∫ p : ℝ × ℝ, saddleKernel n p) / Real.sqrt (2 * Real.pi) =
      (contourIntegral n (r n)).re /
        (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n)
    rw [contourIntegral_eq_planar n (r n) (hr n), Complex.ofReal_re, planarMoment_rescale n hn',
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), saddleScale]
    have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn'').ne'
    have hp : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
    field_simp [hc.ne', hs, hp]
