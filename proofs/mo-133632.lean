import OMAStatements.S_mo_133632
import Mathlib

open MeasureTheory Filter Topology Set

namespace OMA.P133632

noncomputable def ff (x : ℝ) : ℂ := ((max x 0 * Real.exp (-x) : ℝ) : ℂ)

noncomputable def FF (z : ℂ) : ℂ := 1 / (1 + Complex.I * z) ^ 2

lemma ff_cont : Continuous ff := by
  unfold ff; fun_prop

lemma real_int : IntegrableOn (fun x : ℝ => x * Real.exp (-x)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := 2) (by norm_num)
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only
  rw [show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]

lemma ff_int : Integrable ff := by
  have h1 : IntegrableOn (fun x : ℝ => max x 0 * Real.exp (-x)) (Ioi 0) := by
    refine real_int.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp [max_eq_left (le_of_lt (mem_Ioi.mp hx))]
  have h2 : Integrable (fun x : ℝ => max x 0 * Real.exp (-x)) :=
    h1.integrable_of_forall_notMem_eq_zero (fun x hx => by
      simp only [mem_Ioi, not_lt] at hx
      simp [max_eq_right hx])
  exact h2.ofReal

lemma key (r : ℂ) (hr : r.re = 1) :
    ∫ x in Ioi (0:ℝ), (x:ℂ) * Complex.exp (-(r * x)) = 1 / r ^ 2 := by
  have hr0 : r ≠ 0 := by intro h; rw [h] at hr; simp at hr
  have hrn : 1 ≤ ‖r‖ := by
    have := Complex.abs_re_le_norm r
    rw [hr] at this; simpa using this
  set G : ℝ → ℂ := fun x => -((x:ℂ) / r + 1 / r ^ 2) * Complex.exp (-(r * x)) with hG
  have hderiv : ∀ x ∈ Ioi (0:ℝ), HasDerivAt G ((x:ℂ) * Complex.exp (-(r * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
    have h2 : HasDerivAt (fun y : ℝ => -((y:ℂ) / r + 1 / r ^ 2)) (-(1 / r)) x :=
      ((h1.div_const r).add_const (1 / r ^ 2)).neg
    have h3 : HasDerivAt (fun y : ℝ => Complex.exp (-(r * y)))
        (Complex.exp (-(r * x)) * (-(r * 1))) x := ((h1.const_mul r).neg).cexp
    refine (h2.mul h3).congr_deriv ?_
    field_simp
    ring
  have hnormexp : ∀ x : ℝ, ‖Complex.exp (-(r * x))‖ = Real.exp (-x) := by
    intro x
    rw [Complex.norm_exp]
    congr 1
    simp [hr]
  have hint : IntegrableOn (fun x : ℝ => (x:ℂ) * Complex.exp (-(r * x))) (Ioi 0) := by
    refine Integrable.mono' real_int (by fun_prop) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => ?_)
    rw [norm_mul, hnormexp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mem_Ioi.mp hx)]
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hb : Tendsto (fun x : ℝ => x ^ 1 * Real.exp (-x) + Real.exp (-x)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
        Real.tendsto_exp_neg_atTop_nhds_zero
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    rw [hG]
    simp only
    rw [norm_mul, norm_neg, hnormexp, pow_one]
    have hq : ‖(x:ℂ) / r + 1 / r ^ 2‖ ≤ x + 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hx]
      have hr1 : 0 < ‖r‖ := by linarith
      have e1 : x / ‖r‖ ≤ x := div_le_self hx hrn
      have e2 : 1 / ‖r‖ ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      linarith
    have he := Real.exp_pos (-x)
    nlinarith
  have hc : ContinuousWithinAt G (Ici 0) 0 := by
    rw [hG]; exact (by fun_prop : Continuous fun x : ℝ =>
      -((x:ℂ) / r + 1 / r ^ 2) * Complex.exp (-(r * x))).continuousWithinAt
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc hderiv hint hlim, hG]
  simp

lemma fourier (ξ : ℝ) :
    FF ξ = ∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * ff x := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0:ℝ)) (fun x hx => by
    simp only [mem_Ioi, not_lt] at hx
    simp [ff, max_eq_right hx])]
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x : ℝ =>
      (x:ℂ) * Complex.exp (-((1 + Complex.I * ξ) * x))) (fun x hx => by
    simp only [ff]
    rw [max_eq_left (le_of_lt (mem_Ioi.mp hx))]
    push_cast
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    ring)]
  rw [key _ (by simp), FF]

lemma FF_diff : DifferentiableOn ℂ FF {z : ℂ | |z.im| < 1} := by
  intro z hz
  have hz' : |z.im| < 1 := hz
  have hne : (1 + Complex.I * z) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    rw [abs_lt] at hz'
    linarith
  apply DifferentiableAt.differentiableWithinAt
  unfold FF
  exact (differentiableAt_const _).div
    (((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)).pow 2)
    (pow_ne_zero 2 hne)

lemma FF_bound (ξ η c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hη : c ≤ 1 - η) :
    ‖FF ((ξ:ℂ) + η * Complex.I)‖ ≤ (1 / c ^ 2) * (1 + ξ ^ 2)⁻¹ := by
  have hu : ‖1 + Complex.I * ((ξ:ℂ) + η * Complex.I)‖ ^ 2 = (1 - η) ^ 2 + ξ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  unfold FF
  rw [norm_div, norm_one, norm_pow, hu]
  have h1 : c ^ 2 * (1 + ξ ^ 2) ≤ (1 - η) ^ 2 + ξ ^ 2 := by
    have hc2 : c ^ 2 ≤ 1 := pow_le_one₀ hc.le hc1
    nlinarith [mul_self_le_mul_self hc.le hη, mul_le_mul_of_nonneg_right hc2 (sq_nonneg ξ)]
  rw [show (1 / c ^ 2) * (1 + ξ ^ 2)⁻¹ = 1 / (c ^ 2 * (1 + ξ ^ 2)) by field_simp]
  exact one_div_le_one_div_of_le (by positivity) h1

lemma FF_meas (η : ℝ) : AEStronglyMeasurable (fun ξ : ℝ => FF ((ξ:ℂ) + η * Complex.I)) := by
  unfold FF
  exact (by fun_prop : Measurable fun ξ : ℝ =>
    1 / (1 + Complex.I * ((ξ:ℂ) + η * Complex.I)) ^ 2).aestronglyMeasurable

lemma FF_line (η c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hη : c ≤ 1 - η) :
    Integrable (fun ξ : ℝ => FF ((ξ:ℂ) + η * Complex.I)) :=
  (integrable_inv_one_add_sq.const_mul (1 / c ^ 2)).mono' (FF_meas η)
    (ae_of_all _ fun ξ => FF_bound ξ η c hc hc1 hη)

lemma not_bd : ¬ ∃ C : ℝ, ∀ x : ℝ, ‖ff x‖ ≤ C * Real.exp (-1 * |x|) := by
  rintro ⟨C, hC⟩
  have hx : (0:ℝ) < |C| + 1 := by positivity
  have h := hC (|C| + 1)
  unfold ff at h
  have he : 0 < Real.exp (-(|C|+1)) := Real.exp_pos _
  rw [Complex.norm_real, Real.norm_eq_abs, max_eq_left hx.le, abs_of_pos hx,
    abs_of_pos (by positivity : (0:ℝ) < (|C|+1) * Real.exp (-(|C|+1))), neg_one_mul] at h
  have : |C| + 1 ≤ C := le_of_mul_le_mul_right h he
  linarith [le_abs_self C]

end OMA.P133632

open OMA.P133632 in
theorem OMA.solution : type_of% @OMA.S_mo_133632.main := by
  refine ⟨1, ff, FF, one_pos, ff_cont, ff_int, fourier, FF_diff, ?_, ?_, not_bd⟩
  · intro η hη
    have h1 : 0 < 1 - |η| := by linarith
    exact FF_line η (1 - |η|) h1 (by linarith [abs_nonneg η]) (by linarith [le_abs_self η])
  · intro b hb hb1
    refine ⟨1 / (1 - b) ^ 2 * Real.pi, fun η hη => ?_⟩
    rw [abs_lt] at hη
    have hc : 0 < 1 - b := by linarith
    calc (∫ ξ : ℝ, ‖FF ((ξ : ℂ) + η * Complex.I)‖)
        ≤ ∫ ξ : ℝ, (1 / (1 - b) ^ 2) * (1 + ξ ^ 2)⁻¹ :=
          integral_mono (FF_line η (1 - b) hc (by linarith) (by linarith)).norm
            (integrable_inv_one_add_sq.const_mul _)
            (fun ξ => FF_bound ξ η (1 - b) hc (by linarith) (by linarith))
      _ = 1 / (1 - b) ^ 2 * Real.pi := by
          rw [integral_const_mul, integral_univ_inv_one_add_sq]
