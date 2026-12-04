import OMAReductions.R_mo_248187_R1
import Mathlib

open MeasureTheory Filter OMA.S_mo_248187
open scoped Topology

lemma mo248187h1_amp_cont : Continuous amp := by
  unfold amp
  exact (by fun_prop : Continuous fun x : ℝ => 1 + x ^ 2).rpow_const
    (fun x => Or.inl (by positivity))

lemma mo248187h1_phase_cont : Continuous phase := by
  unfold phase
  exact Real.continuous_sqrt.comp (by fun_prop)

lemma mo248187h1_phase_deriv (x : ℝ) : HasDerivAt phase (vel x) x := by
  have hx : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  have h2 : HasDerivAt phase (2 * x / (2 * Real.sqrt (1 + x ^ 2))) x := h1.sqrt hx.ne'
  have hs : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have he : vel x = 2 * x / (2 * Real.sqrt (1 + x ^ 2)) := by
    unfold vel phase
    field_simp
  rw [he]
  exact h2

lemma mo248187h1_phase_lim (a x : ℝ) :
    Tendsto (fun t : ℝ => t * (phase (x + a / t) - phase x)) atTop (𝓝 (a * vel x)) := by
  by_cases ha : a = 0
  · subst ha
    simp
  · have hd := (hasDerivAt_iff_tendsto_slope_zero.mp (mo248187h1_phase_deriv x))
    have h0 : Tendsto (fun t : ℝ => a / t) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact div_ne_zero ha ht.ne'
    have h1 := (hd.comp h0).const_mul a
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [Function.comp, smul_eq_mul]
    field_simp

lemma mo248187h1_pointwise (a x : ℝ) :
    Tendsto (fun t : ℝ => osc t a x) atTop (𝓝 (model a x)) := by
  have h1 : Tendsto (fun t : ℝ => x + a / t) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      ((tendsto_const_nhds (x := a)).div_atTop tendsto_id)
  have h2 : Tendsto (fun t : ℝ => amp x * amp (x + a / t)) atTop (𝓝 (amp x * amp x)) :=
    tendsto_const_nhds.mul ((mo248187h1_amp_cont.tendsto x).comp h1)
  have h3 := mo248187h1_phase_lim a x
  have h4 : Tendsto (fun t : ℝ => ((amp x * amp (x + a / t) : ℝ) : ℂ)) atTop
      (𝓝 ((amp x * amp x : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp h2
  have h5 : Tendsto (fun t : ℝ => Complex.exp
      (Complex.I * ((t * (phase (x + a / t) - phase x) : ℝ) : ℂ))) atTop
      (𝓝 (Complex.exp (Complex.I * ((a * vel x : ℝ) : ℂ)))) :=
    (Complex.continuous_exp.tendsto _).comp
      (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp h3))
  unfold osc model
  rw [sq]
  exact h4.mul h5

lemma mo248187h1_dom (x h : ℝ) (hh : h ^ 2 ≤ 1 / 4) :
    amp x * amp (x + h) ≤ (1 / 4 : ℝ) ^ (-(3 : ℝ) / 4) * (1 + x ^ 2)⁻¹ := by
  have hx : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have h1 : (1 / 4 : ℝ) * (1 + x ^ 2) ≤ 1 + (x + h) ^ 2 := by
    nlinarith [sq_nonneg (x + 4 * h / 3)]
  have h2 : amp (x + h) ≤ ((1 / 4 : ℝ) * (1 + x ^ 2)) ^ (-(3 : ℝ) / 4) := by
    unfold amp
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
  rw [Real.mul_rpow (by norm_num) hx.le] at h2
  have h3 : amp x * amp x ≤ (1 + x ^ 2)⁻¹ := by
    unfold amp
    rw [← Real.rpow_add hx, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg x]) (by norm_num)
  have h0 : 0 ≤ amp x := Real.rpow_nonneg hx.le _
  calc amp x * amp (x + h)
      ≤ amp x * ((1 / 4 : ℝ) ^ (-(3 : ℝ) / 4) * amp x) := mul_le_mul_of_nonneg_left h2 h0
    _ = (1 / 4 : ℝ) ^ (-(3 : ℝ) / 4) * (amp x * amp x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

lemma mo248187h1_norm (t a x : ℝ) : ‖osc t a x‖ = amp x * amp (x + a / t) := by
  have hp : ∀ y : ℝ, 0 ≤ amp y := fun y => Real.rpow_nonneg (by positivity) _
  unfold osc
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp _) (hp _))]

lemma mo248187h1_osc_cont (t a : ℝ) : Continuous (fun x : ℝ => osc t a x) := by
  unfold osc
  exact (Complex.continuous_ofReal.comp
    (mo248187h1_amp_cont.mul (mo248187h1_amp_cont.comp (continuous_id.add continuous_const)))).mul
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul ((mo248187h1_phase_cont.comp
        (continuous_id.add continuous_const)).sub mo248187h1_phase_cont)))))

theorem OMA.solution : OMA.R_mo_248187_R1.H1 := by
  intro a
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ => (1 / 4 : ℝ) ^ (-(3 : ℝ) / 4) * (1 + x ^ 2)⁻¹) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun t => (mo248187h1_osc_cont t a).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (max 1 (2 * |a|))] with t ht
    refine Eventually.of_forall fun x => ?_
    rw [mo248187h1_norm]
    apply mo248187h1_dom
    have ht1 : (1 : ℝ) ≤ t := le_trans (le_max_left _ _) ht
    have ht2 : 2 * |a| ≤ t := le_trans (le_max_right _ _) ht
    have habs : |a / t| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < t), div_le_iff₀ (by linarith)]
      linarith
    have := abs_le.mp habs
    nlinarith
  · exact integrable_inv_one_add_sq.const_mul _
  · exact Eventually.of_forall fun x => mo248187h1_pointwise a x
