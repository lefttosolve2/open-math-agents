import OMAStatements.S_mo_307189

open OMA.S_mo_307189
open Real Set MeasureTheory intervalIntegral
open scoped Interval

theorem OMA.solution : type_of% @OMA.S_mo_307189.main := by
  intro r hr
  have hcount : ValueDistribution.logCounting Complex.exp ⊤ r = 0 := by
    rw [ValueDistribution.logCounting_top, negPart_eq_zero.mpr (MeromorphicOn.AnalyticOnNhd.divisor_nonneg analyticOnNhd_cexp)]
    simp
  refine ⟨hcount, ?_⟩
  rw [ValueDistribution.characteristic, Pi.add_apply, hcount, add_zero,
    ValueDistribution.proximity_top, circleAverage_def]
  simp only [Complex.norm_exp, Real.posLog_apply, Real.log_exp, circleMap_zero_re,
    smul_eq_mul]
  let f : ℝ → ℝ := fun x => max 0 (r * cos x)
  have hf : Continuous f := continuous_const.max (continuous_const.mul continuous_cos)
  have hp := Real.pi_pos
  have h1 : (∫ x in (0 : ℝ)..π / 2, f x) = r := by
    calc
      _ = ∫ x in (0 : ℝ)..π / 2, r * cos x := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (by positivity)]
        intro x hx
        exact max_eq_right (mul_nonneg hr.le
          (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hx.1]) hx.2))
      _ = r := by rw [intervalIntegral.integral_const_mul, integral_cos]; simp
  have h2 : (∫ x in π / 2..π + π / 2, f x) = 0 := by
    calc
      _ = ∫ x in π / 2..π + π / 2, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (by linarith)]
        intro x hx
        exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos hr.le
          (cos_nonpos_of_pi_div_two_le_of_le hx.1 hx.2))
      _ = 0 := by simp
  have hs : sin (π + π / 2) = -1 := by
    rw [add_comm, sin_add_pi, sin_pi_div_two]
  have h3 : (∫ x in π + π / 2..2 * π, f x) = r := by
    calc
      _ = ∫ x in π + π / 2..2 * π, r * cos x := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (by linarith)]
        intro x hx
        apply max_eq_right
        apply mul_nonneg hr.le
        rw [← cos_sub_two_pi x]
        exact cos_nonneg_of_neg_pi_div_two_le_of_le
          (by linarith [hx.1]) (by linarith [hx.2])
      _ = r := by rw [intervalIntegral.integral_const_mul, integral_cos, sin_two_pi, hs]; ring
  have hi : (∫ x in (0 : ℝ)..2 * π, f x) = 2 * r := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 (π + π / 2)) (hf.intervalIntegrable (π + π / 2) (2 * π)),
      ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 (π / 2)) (hf.intervalIntegrable (π / 2) (π + π / 2)),
      h1, h2, h3]
    ring
  change (2 * π)⁻¹ * (∫ x in (0 : ℝ)..2 * π, f x) = r / π
  rw [hi]
  field_simp
