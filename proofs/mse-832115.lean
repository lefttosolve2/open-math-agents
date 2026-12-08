import OMAStatements.S_mse_832115
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_832115.main := by
  have hlo : Filter.Tendsto (fun x : ℝ => 3 / 4 - x⁻¹) Filter.atTop (nhds (3 / 4)) := by
    have h := (tendsto_const_nhds (x := (3 / 4 : ℝ))).sub tendsto_inv_atTop_zero
    rw [sub_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    have ht : x * x⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    have ht0 : 0 < x⁻¹ := inv_pos.mpr (by linarith)
    have ht1 : x⁻¹ ≤ 1 := by nlinarith
    have htt : x⁻¹ * x⁻¹ ≤ x⁻¹ * 1 := mul_le_mul_of_nonneg_left ht1 ht0.le
    have h : 2 * x + 3 / 4 - x⁻¹ ≤ Real.sqrt (4 * x ^ 2 + 3 * x) := (Real.le_sqrt (by linarith : (0 : ℝ) ≤ 2 * x + 3 / 4 - x⁻¹) (by positivity : (0 : ℝ) ≤ 4 * x ^ 2 + 3 * x)).mpr (by nlinarith)
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    have h : Real.sqrt (4 * x ^ 2 + 3 * x) ≤ 2 * x + 3 / 4 := (Real.sqrt_le_left (by linarith : (0 : ℝ) ≤ 2 * x + 3 / 4)).mpr (by nlinarith)
    linarith
