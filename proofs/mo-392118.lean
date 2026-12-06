import OMAStatements.S_mo_392118

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal

namespace OMA.MO392118

open OMA.S_mo_392118

/-- Square root of the stochastic exponential, with unit-magnitude drift
on the second unit interval and its sign chosen by the first increment. -/
noncomputable def terminalRoot (x y : ℝ) : ℝ :=
  Real.exp ((if 0 < x then y else -y) / 2 - 1 / 4)

noncomputable def signDrift (x : ℝ) : ℝ := if 0 < x then 1 else -1

theorem signDrift_sq (x : ℝ) : signDrift x ^ 2 = 1 := by
  unfold signDrift
  split <;> norm_num

noncomputable def elementaryRoot {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (w : Ω) : ℝ :=
  Real.exp ((signDrift (B 1 w) * (B 2 w - B 1 w) -
    (signDrift (B 1 w)) ^ 2 / 2) / 2)

theorem elementaryRoot_eq {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (w : Ω) :
    elementaryRoot B w = terminalRoot (B 1 w) (B 2 w - B 1 w) := by
  rw [elementaryRoot, signDrift_sq, terminalRoot]
  unfold signDrift
  split <;> congr 1 <;> ring

theorem elementaryNovikov {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) :
    Integrable (fun w => Real.exp ((signDrift (B 1 w)) ^ 2 / 2)) P := by
  simp only [signDrift_sq]
  exact integrable_const _

theorem brownian_pair_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    HasLaw (fun w => (B 1 w, B 2 w - B 1 w))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) P := by
  have h₁ := hB.toIsPreBrownianReal.hasLaw_eval 1
  have h₂ : HasLaw (fun w => B 2 w - B 1 w) (gaussianReal 0 1) P := by
    simpa only [one_add_one_eq_two] using (hB.shift 1).toIsPreBrownianReal.hasLaw_eval 1
  have hI := hB.toIsPreBrownianReal.hasIndepIncrements.nat (t := fun n => (n : ℝ≥0))
    (fun a b hab => by change (a : ℝ≥0) ≤ (b : ℝ≥0); exact_mod_cast hab)
  have hij := hI.indepFun (i := 0) (j := 1) (by decide)
  have hI' : IndepFun (fun w => B 1 w - B 0 w) (fun w => B 2 w - B 1 w) P := by
    simpa using hij
  have hzero := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hfirst : (fun w => B 1 w - B 0 w) =ᵐ[P] B 1 := by
    filter_upwards [hzero] with w h
    simp [h]
  have hind := hI'.congr hfirst (Filter.EventuallyEq.rfl : (fun w => B 2 w - B 1 w) =ᵐ[P] _)
  exact ⟨h₁.aemeasurable.prodMk h₂.aemeasurable, by
    rw [hind.map_prod_eq_prod_map_map h₁.aemeasurable h₂.aemeasurable, h₁.map_eq, h₂.map_eq]⟩

noncomputable abbrev ρ : ℝ → ℝ := gaussianPDFReal 0 1
noncomputable abbrev standardGaussian : Measure ℝ := gaussianReal 0 1

theorem rho_pos (x : ℝ) : 0 < ρ x := gaussianPDFReal_pos _ _ _ one_ne_zero

theorem rho_formula (x : ℝ) :
    ρ x = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2) / 2) := by
  simp [gaussianPDFReal_def, mul_assoc]

theorem hasDerivAt_rho (x : ℝ) : HasDerivAt ρ (-x * ρ x) x := by
  have h₀ := (((hasDerivAt_id x).pow 2).neg.div_const 2)
  simp only [id_eq, Nat.cast_ofNat] at h₀
  have h₁ : -(2 * x ^ (2 - 1) * (1 : ℝ)) / 2 = -x := by norm_num; ring
  rw [h₁] at h₀
  have he : HasDerivAt (fun t : ℝ => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2) / 2))
      ((1 / Real.sqrt (2 * Real.pi)) * (Real.exp (-(x ^ 2) / 2) * -x)) x :=
    h₀.exp.const_mul _
  rw [show ρ = fun t => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2) / 2) from
    funext rho_formula]
  rw [show -x * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(x ^ 2) / 2)) =
    (1 / Real.sqrt (2 * Real.pi)) * (Real.exp (-(x ^ 2) / 2) * -x) by ring]
  exact he

theorem rho_contDiff : ContDiff ℝ ∞ ρ := by
  rw [show ρ = fun t => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2) / 2) from
    funext rho_formula]
  fun_prop

theorem test_remove_density (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ) (x : ℝ) :
    ρ x * (x * (φ x / ρ x) - deriv (fun t => φ t / ρ t) x) = - deriv φ x := by
  have h := (hφ x).hasDerivAt.div (hasDerivAt_rho x) (rho_pos x).ne'
  rw [show deriv (fun t => φ t / ρ t) x = _ from h.deriv]
  field_simp [(rho_pos x).ne']
  ring

theorem test_div_rho_contDiff (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun t => φ t / ρ t) :=
  hφ.div rho_contDiff (fun x => (rho_pos x).ne')

theorem test_div_rho_support (φ : ℝ → ℝ) :
    Function.support (fun t => φ t / ρ t) = Function.support φ := by
  ext x
  simp [(rho_pos x).ne']

noncomputable def yBump : ContDiffBump (1 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

noncomputable def upperBranch (y : ℝ) : ℝ := Real.exp (y / 2 - 1 / 4)
noncomputable def lowerBranch (y : ℝ) : ℝ := Real.exp (-y / 2 - 1 / 4)

theorem upper_yBump_integrable : Integrable (fun y => upperBranch y * yBump y) standardGaussian := by
  apply Continuous.integrable_of_hasCompactSupport
  · unfold upperBranch
    exact (by fun_prop : Continuous fun y : ℝ => Real.exp (y / 2 - 1 / 4)).mul yBump.continuous
  · exact yBump.hasCompactSupport.mul_left

theorem lower_yBump_integrable : Integrable (fun y => lowerBranch y * yBump y) standardGaussian := by
  apply Continuous.integrable_of_hasCompactSupport
  · unfold lowerBranch
    exact (by fun_prop : Continuous fun y : ℝ => Real.exp (-y / 2 - 1 / 4)).mul yBump.continuous
  · exact yBump.hasCompactSupport.mul_left

theorem integral_branches_pos :
    (∫ y, lowerBranch y * yBump y ∂standardGaussian) <
      ∫ y, upperBranch y * yBump y ∂standardGaussian := by
  apply sub_pos.mp
  rw [← integral_sub upper_yBump_integrable lower_yBump_integrable,
    integral_gaussianReal_eq_integral_smul (v := 1) one_ne_zero]
  change 0 < ∫ y : ℝ, ρ y * (upperBranch y * yBump y - lowerBranch y * yBump y)
  have hfunc : Continuous (fun y : ℝ => ρ y * (upperBranch y - lowerBranch y) * yBump y) := by
    have h₁ : Continuous upperBranch := by unfold upperBranch; fun_prop
    have h₂ : Continuous lowerBranch := by unfold lowerBranch; fun_prop
    exact (rho_contDiff.continuous.mul (h₁.sub h₂)).mul yBump.continuous
  have hcomp : HasCompactSupport (fun y : ℝ => ρ y * (upperBranch y - lowerBranch y) * yBump y) :=
    yBump.hasCompactSupport.mul_left
  have hnon (y : ℝ) : 0 ≤ ρ y * (upperBranch y - lowerBranch y) * yBump y := by
    by_cases h : yBump y = 0
    · simp [h]
    · have hs : y ∈ Function.support yBump := h
      rw [yBump.support_eq, Metric.mem_ball, Real.dist_eq] at hs
      change |y - 1| < 1 / 2 at hs
      have hy : 0 < y := by have := abs_lt.mp hs; linarith
      have hb : lowerBranch y ≤ upperBranch y :=
        Real.exp_le_exp.mpr (by linarith)
      exact mul_nonneg (mul_nonneg (rho_pos y).le (sub_nonneg.mpr hb)) yBump.nonneg
  have hnonzero : ρ 1 * (upperBranch 1 - lowerBranch 1) * yBump 1 ≠ 0 := by
    rw [yBump.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 4)), mul_one]
    exact (mul_pos (rho_pos 1) (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num [lowerBranch, upperBranch])))).ne'
  have hp := hfunc.integral_pos_of_hasCompactSupport_nonneg_nonzero hcomp hnon hnonzero
    (μ := (volume : Measure ℝ))
  convert hp using 1
  congr 1
  funext y
  ring

private noncomputable def jumpTest (n : ℕ) : ContDiffBump (0 : ℝ) := by
  let r : ℝ := ((n : ℝ) + 3)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  exact ⟨r, 2 * r, hr, by linarith⟩

private theorem jumpTest_rOut (n : ℕ) : (jumpTest n).rOut = 2 / ((n : ℝ) + 3) := by
  simp [jumpTest, div_eq_mul_inv]

private theorem jumpTest_radius_lt_one (n : ℕ) : (jumpTest n).rOut < 1 := by
  rw [jumpTest_rOut, div_lt_iff₀ (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

private theorem jumpTest_support (n : ℕ) : Function.support (jumpTest n : ℝ → ℝ) ⊆ Ioo (-1) 1 := by
  intro x hx
  rw [(jumpTest n).support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  exact abs_lt.mp (hx.trans (jumpTest_radius_lt_one n))

private theorem jumpTest_at_zero (n : ℕ) : jumpTest n 0 = 1 :=
  (jumpTest n).one_of_mem_closedBall (Metric.mem_closedBall_self (jumpTest n).rIn_pos.le)

private theorem jumpTest_at_ends (n : ℕ) : jumpTest n (-1) = 0 ∧ jumpTest n 1 = 0 := by
  constructor <;> apply (jumpTest n).zero_of_le_dist <;>
    norm_num [Real.dist_eq, (jumpTest_radius_lt_one n).le]

private theorem jumpTest_tendsto (x : ℝ) (hx : x ≠ 0) :
    Tendsto (fun n : ℕ => jumpTest n x) atTop (𝓝 0) := by
  have hpos : 0 < |x| := abs_pos.mpr hx
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / |x|)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  symm
  apply (jumpTest n).zero_of_le_dist
  rw [jumpTest_rOut, Real.dist_eq, sub_zero, div_le_iff₀ (by positivity)]
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hN' := (div_lt_iff₀ hpos).mp hN
  have h := mul_le_mul_of_nonneg_right hn' hpos.le
  nlinarith

private theorem jumpTest_left_integral (a b : ℝ) (n : ℕ) :
    (∫ x in (-1 : ℝ)..1, (if 0 < x then a else b) * deriv (jumpTest n) x) = b - a := by
  let φ : ℝ → ℝ := jumpTest n
  have hφ : ContDiff ℝ (1 : WithTop ℕ∞) φ := (jumpTest n).contDiff
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hc : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
  let u : ℝ → ℝ := fun x => (if 0 < x then a else b) * deriv φ x
  let u₁ : ℝ → ℝ := fun x => b * deriv φ x
  let u₂ : ℝ → ℝ := fun x => a * deriv φ x
  have h₁ : EqOn u₁ u (Ioo (-1 : ℝ) 0) := by
    intro x hx
    simp [u, u₁, not_lt_of_ge (le_of_lt hx.2)]
  have h₂ : EqOn u₂ u (Ioo (0 : ℝ) 1) := by
    intro x hx
    simp [u, u₂, hx.1]
  have h₁' : EqOn u₁ u (uIoo (-1 : ℝ) 0) := by
    rw [uIoo_of_le (by norm_num)]
    exact h₁
  have h₂' : EqOn u₂ u (uIoo (0 : ℝ) 1) := by
    rw [uIoo_of_le (by norm_num)]
    exact h₂
  have hi₁ : IntervalIntegrable u volume (-1) 0 :=
    ((continuous_const.mul hc).intervalIntegrable (-1) 0).congr_uIoo h₁'
  have hi₂ : IntervalIntegrable u volume 0 1 :=
    ((continuous_const.mul hc).intervalIntegrable 0 1).congr_uIoo h₂'
  change (∫ x in (-1 : ℝ)..1, u x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
    ← intervalIntegral.integral_congr_uIoo h₁', ← intervalIntegral.integral_congr_uIoo h₂']
  change (∫ x in (-1 : ℝ)..0, b * deriv φ x) +
    (∫ x in (0 : ℝ)..1, a * deriv φ x) = _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hdiff x) (hc.intervalIntegrable (-1) 0),
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hdiff x) (hc.intervalIntegrable 0 1)]
  change b * (jumpTest n 0 - jumpTest n (-1)) + a * (jumpTest n 1 - jumpTest n 0) = _
  rw [jumpTest_at_zero, (jumpTest_at_ends n).1, (jumpTest_at_ends n).2]
  ring

private noncomputable def uTest (n : ℕ) (x : ℝ) : ℝ := jumpTest n x / ρ x

private theorem uTest_smooth (n : ℕ) : ContDiff ℝ ∞ (uTest n) :=
  test_div_rho_contDiff _ (jumpTest n).contDiff

private theorem uTest_compact (n : ℕ) : HasCompactSupport (uTest n) := by
  change IsCompact (closure (Function.support (uTest n)))
  rw [show Function.support (uTest n) = Function.support (jumpTest n : ℝ → ℝ) from
    test_div_rho_support _]
  exact (jumpTest n).hasCompactSupport

private theorem uTest_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, ‖uTest n x‖ ≤ C := by
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (-1 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩) rho_contDiff.continuous.continuousOn
  refine ⟨1 / ρ x, one_div_nonneg.mpr (rho_pos x).le, fun n t => ?_⟩
  by_cases ht : t ∈ Icc (-1 : ℝ) 1
  · have hρ : ρ x ≤ ρ t := hmin ht
    have hp := rho_pos t
    change ‖jumpTest n t / ρ t‖ ≤ 1 / ρ x
    rw [Real.norm_of_nonneg (div_nonneg (jumpTest n).nonneg hp.le)]
    exact (div_le_div_of_nonneg_right (jumpTest n).le_one hp.le).trans
      (one_div_le_one_div_of_le (rho_pos x) hρ)
  · have hzero : jumpTest n t = 0 := by
      by_contra hn
      exact ht (Ioo_subset_Icc_self (jumpTest_support n hn))
    simp [uTest, hzero, (rho_pos x).le]

private theorem weak_left_tends_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {G : Ω → ℝ} (hG : Integrable G P) :
    Tendsto (fun n : ℕ => ∫ w, G w * uTest n (B 1 w) * yBump (B 2 w - B 1 w) ∂P)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := uTest_bound
  have hX := hB.toIsPreBrownianReal.hasLaw_eval 1
  have hXY := brownian_pair_gaussian hB
  have hY := hXY.aemeasurable.snd
  have hne : ∀ᵐ w ∂P, B 1 w ≠ 0 := by
    rw [ae_iff]
    simp only [not_ne_iff]
    change P ((B 1) ⁻¹' {0}) = 0
    rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable (measurableSet_singleton _),
      hX.map_eq]
    let _ : NullSingletonClass standardGaussian := nullSingletonClass_gaussianReal one_ne_zero
    exact measure_singleton 0
  have hlim : Tendsto (fun n : ℕ => ∫ w, G w * uTest n (B 1 w) *
      yBump (B 2 w - B 1 w) ∂P) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun w => ‖G w‖ * C)
    · exact Eventually.of_forall fun n =>
        (hG.aestronglyMeasurable.mul ((uTest_smooth n).continuous.measurable.comp_aemeasurable
          hX.aemeasurable).aestronglyMeasurable).mul ((yBump.continuous.measurable.comp_aemeasurable
          hY).aestronglyMeasurable)
    · exact Eventually.of_forall fun n => Eventually.of_forall fun w => by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg yBump.nonneg]
        exact (mul_le_of_le_one_right (by positivity) yBump.le_one).trans
          (mul_le_mul_of_nonneg_left (hbound n (B 1 w)) (norm_nonneg _))
    · exact hG.norm.mul_const C
    · filter_upwards [hne] with w hw
      have h := (jumpTest_tendsto (B 1 w) hw).div_const (ρ (B 1 w))
      simpa only [uTest, zero_div, mul_zero, zero_mul] using
        (tendsto_const_nhds.mul h).mul_const (yBump (B 2 w - B 1 w))
  simpa using hlim

private theorem weak_right_constant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (n : ℕ) :
    (∫ w, elementaryRoot B w * (B 1 w * uTest n (B 1 w) -
      deriv (uTest n) (B 1 w)) * yBump (B 2 w - B 1 w) ∂P) =
      (∫ y, upperBranch y * yBump y ∂standardGaussian) -
      (∫ y, lowerBranch y * yBump y ∂standardGaussian) := by
  let q : ℝ → ℝ := fun x => x * uTest n x - deriv (uTest n) x
  have hq : Continuous q :=
    (continuous_id.mul (uTest_smooth n).continuous).sub
      ((uTest_smooth n).continuous_deriv (by norm_num))
  have hqc : HasCompactSupport q :=
    (uTest_compact n).mul_left.sub (uTest_compact n).deriv
  have hqi := hq.integrable_of_hasCompactSupport (μ := standardGaussian) hqc
  let f : ℝ × ℝ → ℝ := fun z => terminalRoot z.1 z.2 * q z.1 * yBump z.2
  have hterm (x y : ℝ) :
      terminalRoot x y = if 0 < x then upperBranch y else lowerBranch y := by
    by_cases h : 0 < x <;> simp [terminalRoot, upperBranch, lowerBranch, h]
  have hf_eq : f = fun z : ℝ × ℝ =>
      (Ioi (0 : ℝ)).indicator q z.1 * (upperBranch z.2 * yBump z.2) +
      (Iic (0 : ℝ)).indicator q z.1 * (lowerBranch z.2 * yBump z.2) := by
    funext z
    by_cases hz : 0 < z.1
    · simp [f, hterm, hz, not_le.mpr hz, mul_assoc, mul_comm]
    · simp [f, hterm, hz, le_of_not_gt hz, mul_assoc, mul_comm]
  have hfi : Integrable f (standardGaussian.prod standardGaussian) := by
    rw [hf_eq]
    exact ((hqi.indicator measurableSet_Ioi).mul_prod upper_yBump_integrable).add
      ((hqi.indicator measurableSet_Iic).mul_prod lower_yBump_integrable)
  simp_rw [elementaryRoot_eq]
  change (∫ w, (f ∘ fun w => (B 1 w, B 2 w - B 1 w)) w ∂P) = _
  rw [(brownian_pair_gaussian hB).integral_comp hfi.aestronglyMeasurable, integral_prod _ hfi]
  let a := ∫ y, upperBranch y * yBump y ∂standardGaussian
  let b := ∫ y, lowerBranch y * yBump y ∂standardGaussian
  have hsection (x : ℝ) : (∫ y, f (x,y) ∂standardGaussian) =
      (if 0 < x then a else b) * q x := by
    simp only [f, hterm]
    by_cases hx : 0 < x
    · simp only [hx, if_true]
      simp_rw [show ∀ y, upperBranch y * q x * yBump y =
        q x * (upperBranch y * yBump y) by intro y; ring]
      rw [integral_const_mul, mul_comm]
    · simp only [hx, if_false]
      simp_rw [show ∀ y, lowerBranch y * q x * yBump y =
        q x * (lowerBranch y * yBump y) by intro y; ring]
      rw [integral_const_mul, mul_comm]
  change (∫ x, ∫ y, f (x,y) ∂standardGaussian ∂standardGaussian) = a - b
  simp_rw [hsection]
  rw [integral_gaussianReal_eq_integral_smul (v := 1) one_ne_zero]
  change (∫ x : ℝ, ρ x * ((if 0 < x then a else b) * q x)) = a - b
  have hcancel (x : ℝ) : ρ x * ((if 0 < x then a else b) * q x) =
      -((if 0 < x then a else b) * deriv (jumpTest n) x) := by
    have hφ : ContDiff ℝ ∞ (jumpTest n : ℝ → ℝ) := (jumpTest n).contDiff
    have hc : ρ x * q x = -deriv (jumpTest n) x :=
      test_remove_density (jumpTest n) (hφ.differentiable (by simp)) x
    rw [mul_left_comm, hc]
    ring
  simp_rw [hcancel]
  rw [integral_neg]
  have hs : Function.support (fun x => (if 0 < x then a else b) * deriv (jumpTest n) x) ⊆
      Ioc (-1 : ℝ) 1 := by
    intro x hx
    have hx' : x ∈ Function.support (deriv (jumpTest n)) := by
      exact fun h => hx (by simp [h])
    have hx'' := support_deriv_subset hx'
    rw [(jumpTest n).tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx''
    have h := jumpTest_radius_lt_one n
    exact ⟨by linarith [(abs_le.mp hx'').1], by linarith [(abs_le.mp hx'').2]⟩
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs, jumpTest_left_integral]
  ring

theorem elementaryRoot_not_weakly_differentiable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) : ¬ HasFirstWeakDerivative P B (elementaryRoot B) := by
  rintro ⟨G, hG, hibp⟩
  have hlim := weak_left_tends_zero hB hG
  have heq (n : ℕ) := (hibp (uTest n) yBump (uTest_smooth n) (uTest_compact n)
    yBump.contDiff yBump.hasCompactSupport).trans (weak_right_constant hB n)
  simp_rw [heq] at hlim
  have hzero := tendsto_nhds_unique hlim tendsto_const_nhds
  exact (sub_pos.mpr integral_branches_pos).ne' hzero.symm

end OMA.MO392118

open OMA.MO392118 in
theorem OMA.solution : type_of% @OMA.S_mo_392118.main := by
  intro Ω _ P _ B hB

  refine ⟨signDrift, ?_, ?_, elementaryNovikov P B,
    elementaryRoot_not_weakly_differentiable hB⟩
  · exact Measurable.ite measurableSet_Ioi measurable_const measurable_const
  · intro x
    unfold signDrift
    split <;> norm_num
