import OMAStatements.S_arxiv_2105_00779

/-!
# A global representation of the fractional logistic solution

Source: https://arxiv.org/abs/2105.00779, abstract and Sections 2 and 4.
Credit: @marcusbuffett

Exponential damping makes the Volterra operator with clipped logistic
nonlinearity contract by a factor of one half. The limit stays in the unit
interval because at an upward crossing the nonlinear contribution vanishes on
the overshoot and the kernel decreases with time. The original logistic
nonlinearity therefore applies to the limit. The proof verifies the Caputo
equation by the Laplace convolution identity.
-/

open Filter MeasureTheory Set
open scoped Topology NNReal

noncomputable section

namespace OMA
open S_arxiv_2105_00779
open BoundedContinuousFunction

variable {α c : ℝ}

private def clip (x : ℝ) : ℝ := max 0 (min 1 x)

private lemma clip_range (x : ℝ) : clip x ∈ Icc 0 1 := by
  change 0 ≤ max 0 (min 1 x) ∧ max 0 (min 1 x) ≤ 1
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clip_eq {x : ℝ} (hx : x ∈ Icc 0 1) : clip x = x := by
  simp [clip, min_eq_right hx.2, max_eq_right hx.1]

private lemma clipped_continuous : Continuous clippedLogistic := by
  unfold clippedLogistic logistic
  fun_prop

private lemma clipped_range (x : ℝ) : clippedLogistic x ∈ Icc 0 1 := by
  have ⟨hx₀, hx₁⟩ := clip_range x
  change 0 ≤ clip x * (1 - clip x) ∧ clip x * (1 - clip x) ≤ 1
  exact ⟨mul_nonneg hx₀ (by linarith), by nlinarith [sq_nonneg (clip x)]⟩

private lemma clipped_lipschitz (x y : ℝ) :
    ‖clippedLogistic x - clippedLogistic y‖ ≤ ‖x - y‖ := by
  have hclip : LipschitzWith 1 clip :=
    (LipschitzWith.id.const_min 1).const_max 0
  have hxy := hclip.dist_le_mul x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hxy
  have ⟨hx₀, hx₁⟩ := clip_range x
  have ⟨hy₀, hy₁⟩ := clip_range y
  have hab : ‖1 - clip x - clip y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  change ‖clip x * (1 - clip x) - clip y * (1 - clip y)‖ ≤ ‖x - y‖
  rw [show clip x * (1 - clip x) - clip y * (1 - clip y) =
    (clip x - clip y) * (1 - clip x - clip y) by ring, norm_mul]
  calc
    _ ≤ ‖clip x - clip y‖ * 1 := mul_le_mul_of_nonneg_left hab (norm_nonneg _)
    _ ≤ _ := by simpa [Real.norm_eq_abs] using hxy

private def rate (α : ℝ) : ℝ := (2 : ℝ) ^ (1 / α)
private def damping (α t : ℝ) : ℝ := Real.exp (-(rate α * max 0 t))
private def amplification (α t : ℝ) : ℝ := Real.exp (rate α * max 0 t)
private def weight (α r : ℝ) : ℝ := kernel α r * Real.exp (-(rate α * r))
private def halfVolume : Measure ℝ := volume.restrict (Ioi 0)

private lemma rate_pos (α : ℝ) : 0 < rate α := Real.rpow_pos_of_pos (by norm_num) _

private lemma damping_mul_amplification (α t : ℝ) :
    damping α t * amplification α t = 1 := by
  simp [damping, amplification, ← Real.exp_add]

private lemma damping_range (α t : ℝ) : damping α t ∈ Icc 0 1 := by
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
  exact neg_nonpos.mpr (mul_nonneg (rate_pos α).le (le_max_left _ _))

private lemma weight_nonneg (hα : 0 < α) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ weight α r :=
  mul_nonneg (div_nonneg (Real.rpow_nonneg hr _) (Real.Gamma_pos_of_pos hα).le)
    (Real.exp_pos _).le

private lemma weight_integral (hα : 0 < α) : ∫ r, weight α r ∂halfVolume = 1 / 2 := by
  unfold halfVolume weight kernel
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div, Real.integral_rpow_mul_exp_neg_mul_Ioi hα (rate_pos α)]
  have hpow : (rate α) ^ α = 2 := by
    rw [rate, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      div_mul_cancel₀ _ hα.ne', Real.rpow_one]
  rw [one_div, Real.inv_rpow (rate_pos α).le, hpow]
  field_simp [(Real.Gamma_pos_of_pos hα).ne']

private lemma weight_integrable (hα : 0 < α) : Integrable (weight α) halfVolume := by
  by_contra h
  have h0 := integral_undef h
  rw [weight_integral hα] at h0
  norm_num at h0

private def forcing (α s x : ℝ) : ℝ :=
  damping α s * clippedLogistic (amplification α s * x)

private lemma forcing_range (α s x : ℝ) : forcing α s x ∈ Icc 0 1 := by
  have ⟨h₀, h₁⟩ := damping_range α s
  have ⟨k₀, k₁⟩ := clipped_range (amplification α s * x)
  exact ⟨mul_nonneg h₀ k₀, by simpa [forcing] using mul_le_mul h₁ k₁ k₀ zero_le_one⟩

private lemma forcing_lipschitz (α s x y : ℝ) :
    ‖forcing α s x - forcing α s y‖ ≤ ‖x - y‖ := by
  have hd := (damping_range α s).1
  have he : 0 ≤ amplification α s := (Real.exp_pos _).le
  calc
    ‖forcing α s x - forcing α s y‖ =
        damping α s * ‖clippedLogistic (amplification α s * x) -
          clippedLogistic (amplification α s * y)‖ := by
      rw [forcing, forcing, ← mul_sub, norm_mul, Real.norm_of_nonneg hd]
    _ ≤ damping α s * ‖amplification α s * x - amplification α s * y‖ :=
      mul_le_mul_of_nonneg_left (clipped_lipschitz _ _) hd
    _ = _ := by rw [← mul_sub, norm_mul, Real.norm_of_nonneg he, ← mul_assoc,
      damping_mul_amplification, one_mul]

private def dampedIntegrand (α : ℝ) (f : ℝ → ℝ) (t r : ℝ) : ℝ :=
  if r < t then weight α r * forcing α (t - r) (f (t - r)) else 0

private lemma dampedIntegrand_measurable (α t : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) : Measurable (dampedIntegrand α f t) := by
  unfold dampedIntegrand weight kernel forcing damping amplification
  refine Measurable.ite measurableSet_Iio ?_ measurable_const
  exact ((measurable_id.pow_const _).div_const _).mul
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable) |>.mul
    (((Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.max (continuous_const.sub continuous_id))).neg).measurable).mul
        (clipped_continuous.measurable.comp
          (((Real.continuous_exp.comp (continuous_const.mul
            (continuous_const.max (continuous_const.sub continuous_id)))).measurable).mul
            (hf.measurable.comp (measurable_const.sub measurable_id)))))

private lemma halfVolume_pos : ∀ᵐ r ∂halfVolume, 0 < r :=
  ae_restrict_mem measurableSet_Ioi

private lemma dampedIntegrand_bound (hα : 0 < α) (f : ℝ → ℝ) (t : ℝ) :
    ∀ᵐ r ∂halfVolume, ‖dampedIntegrand α f t r‖ ≤ weight α r := by
  filter_upwards [halfVolume_pos] with r hr
  have hw := weight_nonneg hα hr.le
  by_cases hrt : r < t
  · have ⟨h₀, h₁⟩ := forcing_range α (t - r) (f (t - r))
    simp only [dampedIntegrand, if_pos hrt, Real.norm_of_nonneg (mul_nonneg hw h₀)]
    exact mul_le_of_le_one_right hw h₁
  · simpa [dampedIntegrand, hrt] using hw

private lemma dampedIntegrand_integrable (hα : 0 < α) {f : ℝ → ℝ}
    (hf : Continuous f) (t : ℝ) : Integrable (dampedIntegrand α f t) halfVolume :=
  (weight_integrable hα).mono' (dampedIntegrand_measurable α t hf).aestronglyMeasurable
    (dampedIntegrand_bound hα f t)

private lemma dampedIntegral_continuous (hα : 0 < α) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun t => ∫ r, dampedIntegrand α f t r ∂halfVolume) := by
  refine continuous_iff_continuousAt.mpr fun t => continuousAt_of_dominated
    (Eventually.of_forall fun x => (dampedIntegrand_measurable α x hf).aestronglyMeasurable)
    (Eventually.of_forall fun x => dampedIntegrand_bound hα f x)
    (weight_integrable hα) ?_
  have ht : ∀ᵐ r ∂halfVolume, r ≠ t := by
    have : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ t := by
      rw [ae_iff]
      simp
    exact ae_restrict_of_ae this
  filter_upwards [ht] with r hr
  rcases lt_or_gt_of_ne hr with h | h
  · have hc : Continuous (fun x => weight α r * forcing α (x - r) (f (x - r))) := by
      unfold forcing damping amplification clippedLogistic logistic
      fun_prop
    refine hc.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with x hx
    simp [dampedIntegrand, hx]
  · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with x hx
    simp [dampedIntegrand, not_lt_of_ge hx.le]

private def initial (α c : ℝ) : ℝ →ᵇ ℝ :=
  ofNormedAddCommGroup (fun t => damping α t * c) (by unfold damping; fun_prop) ‖c‖ (by
    intro t
    rw [norm_mul, Real.norm_of_nonneg (damping_range α t).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (damping_range α t).2)

private def dampedStep (hα : 0 < α) (c : ℝ) (f : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  initial α c + ofNormedAddCommGroup (fun t => ∫ r, dampedIntegrand α f t r ∂halfVolume)
    (dampedIntegral_continuous hα f.continuous) (1 / 2) (by
      intro t
      rw [← weight_integral hα]
      exact norm_integral_le_of_norm_le (weight_integrable hα) (dampedIntegrand_bound hα f t))

private lemma dampedStep_apply (hα : 0 < α) (c : ℝ) (f : ℝ →ᵇ ℝ) (t : ℝ) :
    dampedStep hα c f t = damping α t * c +
      ∫ r, dampedIntegrand α f t r ∂halfVolume := rfl

private lemma step_contracting (hα : 0 < α) (c : ℝ) :
    ContractingWith (1 / 2 : ℝ≥0) (dampedStep hα c) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  change ‖dampedStep hα c f - dampedStep hα c g‖ ≤ (1 / 2 : ℝ) * ‖f - g‖
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro t
  rw [BoundedContinuousFunction.sub_apply, dampedStep_apply, dampedStep_apply, add_sub_add_left_eq_sub,
    ← integral_sub (dampedIntegrand_integrable hα f.continuous t)
      (dampedIntegrand_integrable hα g.continuous t)]
  calc
    _ ≤ ∫ r, weight α r * ‖f - g‖ ∂halfVolume := by
      apply norm_integral_le_of_norm_le ((weight_integrable hα).mul_const _)
      filter_upwards [halfVolume_pos] with r hr
      have hw := weight_nonneg hα hr.le
      by_cases hrt : r < t
      · simp only [dampedIntegrand, if_pos hrt, ← mul_sub, norm_mul, Real.norm_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left ((forcing_lipschitz α (t - r) _ _).trans
          (norm_coe_le_norm (f - g) (t - r))) hw
      · simp only [dampedIntegrand, if_neg hrt, sub_self, norm_zero]
        positivity
    _ = _ := by rw [integral_mul_const, weight_integral hα]

private lemma amplify_damping (α t : ℝ) :
    amplification α t * damping α t = 1 := by
  rw [mul_comm, damping_mul_amplification]

private lemma dampedIntegral_eq (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    ∫ r, dampedIntegrand α f t r ∂halfVolume =
      ∫ r in Ioo 0 t, weight α r * forcing α (t - r) (f (t - r)) := by
  unfold halfVolume
  change (∫ r, (Iio t).indicator (fun r => weight α r * forcing α (t - r) (f (t - r))) r
    ∂volume.restrict (Ioi 0)) = _
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  rw [inter_comm]
  rfl

private lemma amplify_step (hα : 0 < α) (c : ℝ) (f : ℝ →ᵇ ℝ) (t : ℝ) :
    amplification α t * dampedStep hα c f t =
      quadrature α c (fun s => amplification α s * f s) t := by
  rw [dampedStep_apply, dampedIntegral_eq, mul_add, ← mul_assoc, amplify_damping, one_mul,
    ← integral_const_mul]
  unfold quadrature fractionalIntegral
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have htr : 0 ≤ t - r := by have := hr.2; linarith
  have ht : 0 ≤ t := hr.1.le.trans hr.2.le
  simp only [Function.comp_apply, weight, forcing, damping, amplification,
    max_eq_right ht, max_eq_right htr]
  have hexp : Real.exp (rate α * t) * Real.exp (-(rate α * r)) *
      Real.exp (-(rate α * (t - r))) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    convert Real.exp_zero using 2
    ring
  calc
    _ = kernel α r * (Real.exp (rate α * t) * Real.exp (-(rate α * r)) *
          Real.exp (-(rate α * (t - r)))) *
          clippedLogistic (Real.exp (rate α * (t - r)) * f (t - r)) := by ring
    _ = _ := by rw [hexp, mul_one]

private lemma amplified_iterate (hα : 0 < α) (c : ℝ) (n : ℕ) (t : ℝ) :
    amplification α t * (dampedStep hα c)^[n] (initial α c) t =
      (quadrature α c)^[n] (fun _ => c) t := by
  induction n generalizing t with
  | zero =>
    change amplification α t * (damping α t * c) = c
    rw [← mul_assoc, amplify_damping, one_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', amplify_step]
    congr 2
    funext s
    exact ih s

private lemma fractionalIntegral_swap (α t : ℝ) (f : ℝ → ℝ) :
    fractionalIntegral α f t = ∫ s in Ioo (0 : ℝ) t, kernel α (t - s) * f s := by
  unfold fractionalIntegral
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  rw [← integral_sub_left_eq_self ((Ioo 0 t).indicator (fun r => kernel α r * f (t - r))) volume t]
  congr 1
  funext s
  have hmem : t - s ∈ Ioo 0 t ↔ s ∈ Ioo 0 t := by
    simp only [mem_Ioo]
    constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  by_cases hs : s ∈ Ioo 0 t
  · rw [indicator_of_mem hs, indicator_of_mem (hmem.mpr hs), sub_sub_cancel]
  · rw [indicator_of_notMem hs, indicator_of_notMem (fun h => hs (hmem.mp h))]

private lemma kernel_integrable (hα : 0 < α) (t : ℝ) : IntegrableOn (kernel α) (Ioo 0 t) := by
  by_cases ht : 0 < t
  · exact ((intervalIntegral.integrableOn_Ioo_rpow_iff ht).2 (by linarith)).div_const _
  · simp [Ioo_eq_empty ht]

private lemma reflected_integrable (hα : 0 < α) (t : ℝ) :
    IntegrableOn (fun s => kernel α (t - s)) (Ioo 0 t) := by
  rw [← integrable_indicator_iff measurableSet_Ioo]
  have h := (integrable_indicator_iff measurableSet_Ioo).2 (kernel_integrable hα t)
  have hi := ((volume : Measure ℝ).measurePreserving_sub_left t).integrable_comp_of_integrable h
  convert hi using 1
  funext s
  have hmem : t - s ∈ Ioo 0 t ↔ s ∈ Ioo 0 t := by
    simp only [mem_Ioo]
    constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  by_cases hs : s ∈ Ioo 0 t
  · rw [indicator_of_mem hs]
    exact (indicator_of_mem (hmem.mpr hs) _).symm
  · rw [indicator_of_notMem hs]
    exact (indicator_of_notMem (fun h => hs (hmem.mp h)) _).symm

private lemma clipped_reflected_integrable (hα : 0 < α) (t : ℝ) {u : ℝ → ℝ}
    (hu : Continuous u) :
    IntegrableOn (fun s => kernel α (t - s) * clippedLogistic (u s)) (Ioo 0 t) := by
  apply (reflected_integrable hα t).mono'
  · exact ((((measurable_const.sub measurable_id).pow_const _).div_const _).mul
      (clipped_continuous.measurable.comp hu.measurable)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
    have hpos : 0 ≤ kernel α (t - s) :=
      div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (Real.Gamma_pos_of_pos hα).le
    have hf := clipped_range (u s)
    rw [norm_mul, Real.norm_of_nonneg hpos, Real.norm_of_nonneg hf.1]
    exact mul_le_of_le_one_right hpos hf.2

private lemma kernel_nonneg (hα : 0 < α) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ kernel α r :=
  div_nonneg (Real.rpow_nonneg hr _) (Real.Gamma_pos_of_pos hα).le

private lemma stays_in_unit_interval (hα : 0 < α) (ha : α < 1)
    (hc : 0 < c) (hc' : c < 1) {u : ℝ → ℝ} (hu : Continuous u)
    (hfix : ∀ t, u t = quadrature α c u t) (t : ℝ) (ht : 0 ≤ t) :
    u t ∈ Icc 0 1 := by
  have u_zero : u 0 = c := by
    rw [hfix, quadrature, fractionalIntegral]
    simp
  have lower : c ≤ u t := by
    rw [hfix, quadrature, fractionalIntegral_swap]
    refine le_add_of_nonneg_right (setIntegral_nonneg measurableSet_Ioo ?_)
    intro s hs
    exact mul_nonneg (kernel_nonneg hα (sub_nonneg.mpr hs.2.le)) (clipped_range _).1
  refine ⟨hc.le.trans lower, le_of_not_gt ?_⟩
  intro hut
  let good := Icc (0 : ℝ) t ∩ u ⁻¹' Iic 1
  have hgood : IsCompact good :=
    isCompact_Icc.inter_right (isClosed_Iic.preimage hu)
  have hnonempty : good.Nonempty := ⟨0, ⟨⟨le_rfl, ht⟩, by simpa [u_zero] using hc'.le⟩⟩
  obtain ⟨y, hy, hGreatest⟩ := hgood.exists_isGreatest hnonempty
  have hyt : y < t := lt_of_le_of_ne hy.1.2 fun heq => hut.not_ge (heq ▸ hy.2)
  have hy₁ : u y = 1 := by
    apply le_antisymm hy.2
    by_contra! hlt
    obtain ⟨s, hs, hs₁⟩ := intermediate_value_Icc hyt.le hu.continuousOn
      ⟨hlt.le, hut.le⟩
    have hsy : s ≤ y := hGreatest ⟨⟨hy.1.1.trans hs.1, hs.2⟩, hs₁.le⟩
    have heq : s = y := le_antisymm hsy hs.1
    exact hlt.ne (heq ▸ hs₁)
  have hs_zero (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t \ Ioo 0 y) :
      kernel α (t - s) * clippedLogistic (u s) = 0 := by
    have hys : y ≤ s := le_of_not_gt (fun h => hs.2 ⟨hs.1.1, h⟩)
    have hus : 1 ≤ u s := by
      rcases hys.eq_or_lt with heq | hlt
      · simp [← heq, hy₁]
      · exact (lt_of_not_ge (fun h => hlt.not_ge (hGreatest ⟨⟨hs.1.1.le, hs.1.2.le⟩, h⟩))).le
    simp [clippedLogistic, logistic, min_eq_left hus]
  have hcut := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) measurableSet_Ioo
    (Ioo_subset_Ioo_right hyt.le) hs_zero
  have hle : u t ≤ u y := by
    conv_lhs => rw [hfix t, quadrature, fractionalIntegral_swap]
    conv_rhs => rw [hfix y, quadrature, fractionalIntegral_swap]
    simp only [Function.comp_apply]
    rw [hcut]
    rw [add_le_add_iff_left]
    apply setIntegral_mono_on
    · exact (clipped_reflected_integrable hα t hu).mono_set (Ioo_subset_Ioo_right hyt.le)
    · exact clipped_reflected_integrable hα y hu
    · exact measurableSet_Ioo
    · intro s hs
      apply mul_le_mul_of_nonneg_right _ (clipped_range _).1
      unfold kernel
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.2) (sub_le_sub_right hyt.le _)
          (by linarith)) (Real.Gamma_pos_of_pos hα).le
  exact hut.not_ge (hy₁ ▸ hle)

private lemma eq_logistic_of_clipped {x : ℝ} (hx : x ∈ Icc 0 1) :
    clippedLogistic x = logistic x := by
  change logistic (clip x) = logistic x
  rw [clip_eq hx]

private lemma solution_eq_weighted_fixed_point (hα : 0 < α)
    {u : ℝ → ℝ} (hu : IsLogisticSolution α c u) :
    ∀ t ≥ 0, u t = amplification α t *
      (step_contracting hα c).fixedPoint (dampedStep hα c) t := by
  let v : ℝ → ℝ := fun t => u (max 0 t)
  have hv : Continuous v :=
    hu.1.comp_continuous (continuous_const.max continuous_id) (fun t => show (0 : ℝ) ≤ max 0 t from le_max_left _ _)
  have hv' (t : ℝ) : v t ∈ Icc 0 1 := hu.2.1 _ (le_max_left _ _)
  let f : ℝ →ᵇ ℝ := ofNormedAddCommGroup (fun t => damping α t * v t)
    (by apply Continuous.mul _ hv; unfold damping; fun_prop) 1 (by
      intro t
      have ⟨hd₀, hd₁⟩ := damping_range α t
      have ⟨hv₀, hv₁⟩ := hv' t
      rw [norm_mul, Real.norm_of_nonneg hd₀, Real.norm_of_nonneg hv₀]
      simpa using mul_le_mul hd₁ hv₁ hv₀ zero_le_one)
  have hf (t : ℝ) : amplification α t * f t = v t := by
    change amplification α t * (damping α t * v t) = v t
    rw [← mul_assoc, amplify_damping, one_mul]
  have hvfix (t : ℝ) : v t = quadrature α c v t := by
    by_cases ht : 0 ≤ t
    · have hv_eq (s : ℝ) (hs : 0 ≤ s) : v s = u s := by
        simp [v, max_eq_right hs]
      rw [hv_eq t ht, quadrature, hu.2.2 t ht]
      congr 1
      unfold fractionalIntegral
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      have hr' : 0 ≤ t - r := sub_nonneg.mpr hr.2.le
      simp [Function.comp_apply, hv_eq (t - r) hr',
        eq_logistic_of_clipped (hu.2.1 _ hr')]
    · have hzero := hu.2.2 0 le_rfl
      simp [fractionalIntegral] at hzero
      simp [v, max_eq_left (le_of_not_ge ht), quadrature, fractionalIntegral,
        Ioo_eq_empty (fun h => ht h.le), hzero]
  have hf_fixed : Function.IsFixedPt (dampedStep hα c) f := by
    ext t
    have hpos : 0 < amplification α t := Real.exp_pos _
    apply mul_left_cancel₀ hpos.ne'
    rw [amplify_step, hf]
    simp_rw [hf]
    exact (hvfix t).symm
  intro t ht
  have huniq := (step_contracting hα c).fixedPoint_unique hf_fixed
  rw [← huniq, hf]
  simp [v, max_eq_right ht]

private lemma laplaceKernel_integral (hα : 0 < α) {p : ℝ} (hp : 0 < p) :
    laplace p (kernel α) = (1 / p) ^ α := by
  calc
    laplace p (kernel α) =
        ∫ t in Ioi (0 : ℝ), (t ^ (α - 1) * Real.exp (-(p * t))) / Real.Gamma α := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      unfold kernel
      ring
    _ = _ := by
      rw [integral_div, Real.integral_rpow_mul_exp_neg_mul_Ioi hα hp,
        mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hα).ne']

private lemma laplaceKernel_integrable (hα : 0 < α) {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t => Real.exp (-(p * t)) * kernel α t) (Ioi 0) := by
  by_contra h
  have h0 : laplace p (kernel α) = 0 := integral_undef h
  rw [laplaceKernel_integral hα hp] at h0
  exact (Real.rpow_pos_of_pos (by positivity) _).ne' h0

private lemma laplaceOne (p : ℝ) (hp : 0 < p) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-(p * t))) = 1 / p := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (by norm_num) hp
  simpa using h

private lemma laplaceBounded_integrable {p : ℝ} (hp : 0 < p) {f : ℝ → ℝ}
    (hf : Continuous f) (hf_bound : ∀ t > 0, ‖f t‖ ≤ 1) :
    IntegrableOn (fun t => Real.exp (-(p * t)) * f t) (Ioi 0) := by
  have he : IntegrableOn (fun t => Real.exp (-(p * t))) (Ioi 0) := by
    by_contra h
    have h0 := integral_undef h
    rw [laplaceOne _ hp] at h0
    exact (one_div_pos.mpr hp).ne' h0
  apply he.mono' (by exact
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul hf).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (hf_bound t ht)

private lemma laplace_fractionalIntegral (hα : 0 < α) {p : ℝ} (hp : 0 < p)
    {f : ℝ → ℝ} (hf : Continuous f) (hf_bound : ∀ t > 0, ‖f t‖ ≤ 1) :
    laplace p (fractionalIntegral α f) = (1 / p) ^ α * laplace p f := by
  let k : ℝ → ℝ := fun t => Real.exp (-(p * t)) * kernel α t
  let g : ℝ → ℝ := fun t => Real.exp (-(p * t)) * f t
  have h := integral_posConvolution (laplaceKernel_integrable hα hp)
    (laplaceBounded_integrable hp hf hf_bound) (ContinuousLinearMap.mul ℝ ℝ)
  simp only [ContinuousLinearMap.mul_apply'] at h
  change (∫ t in Ioi (0 : ℝ), ∫ r in 0..t, k r * g (t - r)) = laplace p (kernel α) * laplace p f at h
  rw [laplaceKernel_integral hα hp] at h
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
  unfold fractionalIntegral
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  dsimp [k, g]
  rw [show -(p * t) = -(p * r) + -(p * (t - r)) by ring, Real.exp_add]
  ring

private lemma caputo_of_volterra (hα : 0 < α) {u : ℝ → ℝ}
    (hu : Continuous u) (hs : IsLogisticSolution α c u) :
    IsCaputoSolution α c u := by
  refine ⟨by simpa [fractionalIntegral] using hs.2.2 0 le_rfl, fun p hp => ?_⟩
  let f := logistic ∘ u
  have hf : Continuous f := by
    apply Continuous.comp _ hu
    unfold logistic
    fun_prop
  have hf_bound (t : ℝ) (ht : 0 < t) : ‖f t‖ ≤ 1 := by
    change ‖logistic (u t)‖ ≤ 1
    rw [← eq_logistic_of_clipped (hs.2.1 t ht.le),
      Real.norm_of_nonneg (clipped_range _).1]
    exact (clipped_range _).2
  have hu_bound (t : ℝ) (ht : 0 < t) : ‖u t‖ ≤ 1 :=
    (Real.norm_of_nonneg (hs.2.1 t ht.le).1).symm ▸ (hs.2.1 t ht.le).2
  have h1 := laplaceBounded_integrable hp hu hu_bound
  have h2 := laplaceBounded_integrable hp (f := fun _ => (1 : ℝ)) continuous_const (by simp)
  simp only [mul_one] at h2
  have heq : laplace p u - c / p = laplace p (fractionalIntegral α f) := by
    unfold laplace
    rw [div_eq_mul_inv, ← one_div, ← laplaceOne p hp, ← integral_const_mul]
    have h2' : IntegrableOn (fun t => c * Real.exp (-(p * t))) (Ioi 0) :=
      h2.const_mul c
    rw [← integral_sub h1 h2']
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [hs.2.2 t ht.le]
    ring
  rw [heq, laplace_fractionalIntegral hα hp hf hf_bound, one_div,
    Real.inv_rpow hp.le, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hp _).ne', one_mul]

end OMA

open OMA OMA.S_arxiv_2105_00779

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_00779.main := by
  intro α c hα ha hc hc'
  let step := dampedStep hα c
  let start := initial α c
  have hstep : ContractingWith (1 / 2 : ℝ≥0) step := step_contracting hα c
  let limit := hstep.fixedPoint step
  let u : ℝ → ℝ := fun t => amplification α t * limit t
  have hu : Continuous u := by
    apply Continuous.mul _ limit.continuous
    unfold amplification
    fun_prop
  have hfix (t : ℝ) : u t = quadrature α c u t := by
    have hlimit : step limit = limit := hstep.fixedPoint_isFixedPt
    simpa only [step, u, hlimit] using (amplify_step hα c limit t)
  have hunit := stays_in_unit_interval hα ha hc hc' hu hfix
  have hsolution : IsLogisticSolution α c u := by
    refine ⟨hu.continuousOn, hunit, fun t ht => ?_⟩
    rw [hfix t, quadrature]
    congr 1
    unfold fractionalIntegral
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    simp [Function.comp_apply, eq_logistic_of_clipped (hunit (t - r) (sub_nonneg.mpr hr.2.le))]
  have habs (t : ℝ) : Summable (fun n => ‖terms α c n t‖) := by
    have hg : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_norm_lt_one (by norm_num)
    refine (hg.mul_left (amplification α t * dist start (step start))).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun n => ?_
    have hbound := hstep.toLipschitzWith.dist_iterate_succ_le_geometric start n
    have heval := BoundedContinuousFunction.dist_coe_le_dist
      (f := step^[n + 1] start) (g := step^[n] start) t
    unfold terms
    have hpos : 0 < amplification α t := Real.exp_pos _
    rw [← amplified_iterate hα c, ← amplified_iterate hα c, ← mul_sub, norm_mul,
      Real.norm_of_nonneg hpos.le, ← dist_eq_norm]
    change amplification α t * dist (step^[n + 1] start t) (step^[n] start t) ≤ _
    calc
      _ ≤ amplification α t * dist (step^[n + 1] start) (step^[n] start) :=
        mul_le_mul_of_nonneg_left heval (Real.exp_pos _).le
      _ ≤ _ := by
        simpa [mul_assoc, dist_comm] using
          mul_le_mul_of_nonneg_left hbound hpos.le
  have formula_eq (t : ℝ) : globalFormula α c t = u t := by
    have hpoint : Tendsto (fun n => amplification α t * step^[n] start t) atTop (𝓝 (u t)) :=
      (tendsto_const_nhds.mul (((BoundedContinuousFunction.lipschitz_eval_const t).continuous.tendsto limit).comp
        (hstep.tendsto_iterate_fixedPoint start)))
    have hsum : HasSum (fun n => terms α c n t) (u t - c) := by
      apply (hasSum_iff_tendsto_nat_of_summable_norm (habs t)).2
      have hN (n : ℕ) : ∑ k ∈ Finset.range n, terms α c k t =
          amplification α t * step^[n] start t - c := by
        unfold terms
        rw [Finset.sum_range_sub (fun k => (quadrature α c)^[k] (fun _ => c) t)]
        simp only [Function.iterate_zero, id_eq]
        rw [← amplified_iterate hα c]
      simpa only [hN] using hpoint.sub_const c
    unfold globalFormula
    rw [hsum.tsum_eq]
    ring
  have heq : globalFormula α c = u := funext formula_eq
  rw [heq]
  refine ⟨hsolution, caputo_of_volterra hα hu hsolution, fun t _ => habs t, ?_, ?_⟩
  · intro n t ht
    have hstart : dist start (step start) ≤ 1 / 2 := by
      rw [dist_eq_norm]
      apply (BoundedContinuousFunction.norm_le (by norm_num)).2
      intro x
      change ‖damping α x * c - dampedStep hα c start x‖ ≤ 1 / 2
      rw [dampedStep_apply, sub_add_cancel_left, norm_neg, ← weight_integral hα]
      exact norm_integral_le_of_norm_le (weight_integrable hα) (dampedIntegrand_bound hα start x)
    have herr := hstep.apriori_dist_iterate_fixedPoint_le start n
    have hhalf : (↑(1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hhalf] at herr
    have herr' : dist (step^[n] start) limit ≤ (1 / 2 : ℝ) ^ n := by
      refine herr.trans ?_
      calc
        _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n / (1 - 1 / 2) := by
          gcongr
        _ = _ := by ring
    have hpos : 0 < amplification α t := Real.exp_pos _
    rw [← amplified_iterate hα c, show u t = amplification α t * limit t from rfl,
      ← mul_sub, norm_mul, Real.norm_of_nonneg hpos.le, ← dist_eq_norm, dist_comm]
    rw [show Real.exp ((2 : ℝ) ^ (1 / α) * t) = amplification α t by
      simp [rate, amplification, max_eq_right ht]]
    exact mul_le_mul_of_nonneg_left ((BoundedContinuousFunction.dist_coe_le_dist t).trans herr')
      hpos.le
  · intro w hw t ht
    exact solution_eq_weighted_fixed_point hα hw t ht
