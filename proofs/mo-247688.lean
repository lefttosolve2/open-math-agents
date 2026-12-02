import OMAStatements.S_mo_247688
import Mathlib

open MeasureTheory

open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_247688.main := by
  refine ⟨1, one_pos, fun d => ?_⟩
  set E := EuclideanSpace ℝ (Fin d)
  set ψ : ℝ → ℝ := fun s => Real.smoothTransition (1 - s) with hψ
  set K0 : E → ℝ := fun x => ψ (‖x‖ ^ 2) with hK0
  have hK0c : ContDiff ℝ ∞ K0 :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hK0s : HasCompactSupport K0 := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) 1) (fun x hx => ?_)
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    simp only [hK0, hψ]
    apply Real.smoothTransition.zero_of_nonpos
    nlinarith [norm_nonneg x]
  have hK0n : ∀ x, 0 ≤ K0 x := fun x => Real.smoothTransition.nonneg _
  have hI0 : 0 < ∫ x, K0 x := by
    rw [integral_pos_iff_support_of_nonneg hK0n (hK0c.continuous.integrable_of_hasCompactSupport hK0s)]
    refine lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : E) one_pos) (measure_mono ?_)
    intro x hx
    simp only [Metric.mem_ball, dist_zero_right] at hx
    simp only [Function.mem_support, hK0, hψ]
    apply ne_of_gt
    apply Real.smoothTransition.pos_of_pos
    nlinarith [norm_nonneg x]
  set I0 := ∫ x, K0 x with hI0def
  set K1 : E → ℝ := fun x => I0⁻¹ * K0 x with hK1
  have hK1c : ContDiff ℝ ∞ K1 := contDiff_const.mul hK0c
  have hK1s : HasCompactSupport K1 := hK0s.mul_left
  have hfc : Continuous (fun x => ‖fderiv ℝ K1 x‖) :=
    (hK1c.continuous_fderiv (by simp)).norm
  have hfs : HasCompactSupport (fun x => ‖fderiv ℝ K1 x‖) := (hK1s.fderiv (𝕜 := ℝ)).norm
  set J := ∫ x, ‖fderiv ℝ K1 x‖ with hJ
  have hJ0 : 0 ≤ J := integral_nonneg (fun x => norm_nonneg _)
  set R := J + 1 with hR
  have hR0 : 0 < R := by linarith
  set a : ℝ := R⁻¹ with ha
  have ha0 : 0 < a := inv_pos.mpr hR0
  set K : E → ℝ := fun x => a ^ d * K1 (a • x) with hK
  have hfd : ∀ x, HasFDerivAt K (a ^ d • (a • fderiv ℝ K1 (a • x))) x := by
    intro x
    have h1 : HasFDerivAt (fun y : E => a • y) (a • ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).const_smul a
    have h2 := ((hK1c.differentiable (by simp)) (a • x)).hasFDerivAt.comp x h1
    have h3 := h2.const_mul (a ^ d)
    refine h3.congr_fderiv ?_
    ext v
    simp [ContinuousLinearMap.comp_apply, smul_eq_mul]
    try ring
  have hfder : ∀ x, ‖fderiv ℝ K x‖ = a ^ d * a * ‖fderiv ℝ K1 (a • x)‖ := by
    intro x
    rw [(hfd x).fderiv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (pow_pos ha0 d), abs_of_pos ha0]
    ring
  have hfin : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  refine ⟨K, fun r => a ^ d * (I0⁻¹ * ψ ((a * r) ^ 2)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [hK, hK1, hK0, norm_smul, Real.norm_eq_abs, abs_of_pos ha0]
  · exact contDiff_const.mul (hK1c.comp (contDiff_const_smul a))
  · exact (hK1s.comp_smul ha0.ne').mul_left
  · intro x
    exact mul_nonneg (pow_nonneg ha0.le d) (mul_nonneg (inv_nonneg.mpr hI0.le) (hK0n _))
  · simp only [hK]
    rw [integral_const_mul, show (fun x : E => K1 (a • x)) = fun x => K1 (R⁻¹ • x) from rfl,
      Measure.integral_comp_inv_smul_of_nonneg volume K1 hR0.le, hfin, smul_eq_mul]
    simp only [hK1]
    rw [integral_const_mul, ← hI0def, inv_mul_cancel₀ hI0.ne', mul_one, ha, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ hR0.ne')]
  · have : (fun x => ‖fderiv ℝ K x‖) = fun x => a ^ d * a * ‖fderiv ℝ K1 (a • x)‖ := funext hfder
    rw [this]
    exact ((hfc.comp (continuous_const_smul a)).integrable_of_hasCompactSupport
      (hfs.comp_smul ha0.ne')).const_mul _
  · have : (fun x => ‖fderiv ℝ K x‖) = fun x => a ^ d * a * ‖fderiv ℝ K1 (a • x)‖ := funext hfder
    rw [this, integral_const_mul,
      show (fun x : E => ‖fderiv ℝ K1 (a • x)‖) = fun x => ‖fderiv ℝ K1 (R⁻¹ • x)‖ from rfl,
      Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖fderiv ℝ K1 x‖) hR0.le, hfin,
      smul_eq_mul, ← hJ]
    have e : a ^ d * a * (R ^ d * J) = J / R := by
      rw [ha, inv_pow]
      field_simp
    rw [e, div_le_one hR0]
    linarith
