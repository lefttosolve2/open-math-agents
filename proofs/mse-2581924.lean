import OMAStatements.S_mse_2581924
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2581924.main := by
  have key : ∀ x : ℝ, x ≠ 0 → |x| ≤ 1 → |x| / 2 ≤ |Real.sin x| := by
    intro x hx0 h1
    have hb := Real.sin_bound h1
    have hx2 : x ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg x]
    have e1 : |x - x ^ 3 / 6| = |x| * (1 - x ^ 2 / 6) := by
      rw [show x - x ^ 3 / 6 = x * (1 - x ^ 2 / 6) by ring, abs_mul, abs_of_pos (show (0 : ℝ) < 1 - x ^ 2 / 6 by linarith)]
    have e2 := abs_sub_abs_le_abs_sub (x - x ^ 3 / 6) (Real.sin x)
    have e3 : |(x - x ^ 3 / 6) - Real.sin x| = |Real.sin x - (x - x ^ 3 / 6)| := abs_sub_comm _ _
    have hu2 : |x| ^ 2 ≤ 1 := by nlinarith [abs_nonneg x]
    have hu4 : |x| ^ 4 ≤ 1 := by nlinarith [abs_nonneg x]
    have h5 : |x| ^ 5 ≤ |x| := by nlinarith [mul_le_mul_of_nonneg_left hu4 (abs_nonneg x)]
    have hxp : 0 < |x| := abs_pos.mpr hx0
    nlinarith [mul_le_mul_of_nonneg_left hx2 (abs_nonneg x)]
  have hq : Filter.Tendsto (fun x : ℝ => 2 * |x|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have h : Filter.Tendsto (fun x : ℝ => 2 * |x|) (nhds 0) (nhds (2 * |(0 : ℝ)|)) :=
      (continuous_const.mul continuous_abs).tendsto 0
    rw [abs_zero, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hq
  have hb : ∀ᶠ x in nhds (0 : ℝ), |x| ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    exact hx.le
  filter_upwards [nhdsWithin_le_nhds hb, self_mem_nhdsWithin] with x hx1 hx0
  have hx0' : x ≠ 0 := hx0
  have hk := key x hx0' hx1
  have hxa : 0 < |x| := abs_pos.mpr hx0'
  have hsp : 0 < |Real.sin x| := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, div_le_iff₀ hsp]
  nlinarith [mul_le_of_le_one_right (sq_nonneg |x|) (Real.abs_sin_le_one (1 / x)),
    mul_le_mul_of_nonneg_left hk (by linarith : (0 : ℝ) ≤ 2 * |x|)]
