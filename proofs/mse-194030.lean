import OMAStatements.S_mse_194030
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_194030.main := by
  have h4 : (4 : ℝ) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (x := 2) (y := 2) (by norm_num) (by norm_num)]
  have h20 : (20 : ℝ) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) * (5 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [show (20 : ℝ) = 2 * 2 * 5 by norm_num, Real.mul_rpow (x := 2 * 2) (y := 5) (by norm_num) (by norm_num),
      Real.mul_rpow (x := 2) (y := 2) (by norm_num) (by norm_num)]
  have h25 : (25 : ℝ) ^ ((1 : ℝ) / 3) = (5 : ℝ) ^ ((1 : ℝ) / 3) * (5 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [show (25 : ℝ) = 5 * 5 by norm_num, Real.mul_rpow (x := 5) (y := 5) (by norm_num) (by norm_num)]
  have hu : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (x := 2) (by norm_num)]
    norm_num
  have hv : ((5 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (x := 5) (by norm_num)]
    norm_num
  have hu0 : 0 < (2 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hv0 : 0 < (5 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  rw [h4, h20, h25]
  generalize (2 : ℝ) ^ ((1 : ℝ) / 3) = u at hu hu0 ⊢
  generalize (5 : ℝ) ^ ((1 : ℝ) / 3) = v at hv hv0 ⊢
  have hu1 : 5 / 4 < u := by
    by_contra h
    push_neg at h
    nlinarith [mul_nonneg (sub_nonneg.2 h) (by positivity : (0 : ℝ) ≤ (5 / 4) ^ 2 + 5 / 4 * u + u ^ 2)]
  have hv1 : v < 7 / 4 := by
    by_contra h
    push_neg at h
    nlinarith [mul_nonneg (sub_nonneg.2 h) (by positivity : (0 : ℝ) ≤ (7 / 4) ^ 2 + 7 / 4 * v + v ^ 2)]
  have hu2 : 25 / 16 < u * u := by nlinarith
  have hr : 0 ≤ (u + u * u * v - v * v) / 3 := by
    have h6 : 0 < v * (u * u - v + 3 / 16) := mul_pos hv0 (by linarith)
    have h7 : 0 ≤ u + u * u * v - v * v := by nlinarith
    linarith
  have hsq : ((u + u * u * v - v * v) / 3) ^ 2 = v - u * u := by
    linear_combination (u * v ^ 2 * hu + v * hv + 2 * v * hu - 2 * u ^ 2 * hv) / 9
  rw [← hsq, Real.sqrt_sq hr]
