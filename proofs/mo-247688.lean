import OMAStatements.S_mo_247688
import Mathlib

open MeasureTheory Set
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_247688.main := by
  refine ⟨1, zero_lt_one, fun d => ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  let g : E → ℝ := fun x => Real.smoothTransition (1 - ‖x‖ ^ 2)
  have hg : ContDiff ℝ ∞ g :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hg_nonneg (x : E) : 0 ≤ g x := Real.smoothTransition.nonneg _
  have hg_zero (x : E) (hx : 1 ≤ ‖x‖) : g x = 0 := by
    exact Real.smoothTransition.zero_of_nonpos (by nlinarith)
  have hg_compact : HasCompactSupport g := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : E) 1)
    intro x hx
    exact hg_zero x ((not_le.mp (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)).le)
  let I : ℝ := ∫ x, g x
  have hI : 0 < I := by
    exact integral_pos_of_integrable_nonneg_nonzero (x := (0 : E)) hg.continuous
      (hg.continuous.integrable_of_hasCompactSupport hg_compact) hg_nonneg (by simp [g])
  let J : ℝ := ∫ x, ‖fderiv ℝ g x‖
  have hJ : 0 ≤ J := integral_nonneg (fun _ => norm_nonneg _)
  have hJI : 0 ≤ J / I := div_nonneg hJ hI.le
  let a : ℝ := (1 + J / I)⁻¹
  have ha : 0 < a := inv_pos.mpr (by linarith)
  let b : ℝ := a ^ Module.finrank ℝ E / I
  have hb : 0 < b := div_pos (pow_pos ha _) hI
  let K : E → ℝ := fun x => b • g (a • x)
  have hK : ContDiff ℝ ∞ K :=
    (hg.comp (contDiff_id.const_smul a)).const_smul b
  have hK_compact : HasCompactSupport K := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : E) a⁻¹)
    intro x hx
    change b • g (a • x) = 0
    rw [hg_zero, smul_zero]
    rw [norm_smul, Real.norm_of_nonneg ha.le, ← div_le_iff₀' ha, one_div]
    exact (not_le.mp (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)).le
  have hnorm (x : E) : ‖fderiv ℝ K x‖ = (b * a) * ‖fderiv ℝ g (a • x)‖ := by
    unfold K
    have hcomp : DifferentiableAt ℝ (fun y : E => g (a • y)) x :=
      (hg.comp (contDiff_id.const_smul a)).differentiable (by simp) x
    rw [fderiv_fun_const_smul hcomp,
      fderiv_comp_smul, smul_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hb.le ha.le)]
  refine ⟨K, fun r => b * Real.smoothTransition (1 - (a * r) ^ 2), ?_, hK,
    hK_compact, fun x => mul_nonneg hb.le (hg_nonneg _), ?_, ?_, ?_⟩
  · intro x
    simp [K, g, norm_smul, Real.norm_of_nonneg ha.le, smul_eq_mul]
  · change (∫ x, b • g (a • x)) = 1
    rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume g a (hR := ha.le)]
    change b * ((a ^ Module.finrank ℝ E)⁻¹ * I) = 1
    dsimp [b]
    field_simp [(pow_pos ha (Module.finrank ℝ E)).ne', hI.ne']
  · exact (hK.continuous_fderiv (by simp)).norm.integrable_of_hasCompactSupport
      (hK_compact.fderiv ℝ).norm
  · simp_rw [hnorm]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
      (fun x => ‖fderiv ℝ g x‖) a (hR := ha.le)]
    change b * a * ((a ^ Module.finrank ℝ E)⁻¹ * J) ≤ 1
    have hr : b * (a ^ Module.finrank ℝ E)⁻¹ = I⁻¹ := by
      dsimp [b]
      field_simp [(pow_pos ha (Module.finrank ℝ E)).ne', hI.ne']
    calc
      _ = a * ((b * (a ^ Module.finrank ℝ E)⁻¹) * J) := by ring
      _ = (J / I) / (1 + J / I) := by rw [hr]; dsimp [a]; ring
      _ ≤ 1 := (div_le_one (by linarith : 0 < 1 + J / I)).mpr (by linarith)
