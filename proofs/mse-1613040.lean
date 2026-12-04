import OMAStatements.S_mse_1613040
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1613040.main := by
  intro x y z hx hy hz h
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hz0 : 0 < z := by linarith
  have hxyz : y * z + x * z + x * y = 2 * (x * y * z) := by
    have h' := h
    rw [div_add_div _ _ hx0.ne' hy0.ne', div_add_div _ _ (mul_pos hx0 hy0).ne' hz0.ne', div_eq_iff (by positivity)] at h'
    linear_combination h'
  have ha := Real.sq_sqrt (show (0:ℝ) ≤ x - 1 by linarith)
  have hb := Real.sq_sqrt (show (0:ℝ) ≤ y - 1 by linarith)
  have hc := Real.sq_sqrt (show (0:ℝ) ≤ z - 1 by linarith)
  have ha0 := Real.sqrt_nonneg (x - 1)
  have hb0 := Real.sqrt_nonneg (y - 1)
  have hc0 := Real.sqrt_nonneg (z - 1)
  set a := Real.sqrt (x - 1)
  set b := Real.sqrt (y - 1)
  set c := Real.sqrt (z - 1)
  have hS : a ^ 2 * (y * z) + b ^ 2 * (x * z) + c ^ 2 * (x * y) = x * y * z := by
    rw [ha, hb, hc]
    linear_combination (-1 : ℝ) * hxyz
  have key : (a + b + c) ^ 2 * (x * y * z) ≤ (x + y + z) * (a ^ 2 * (y * z) + b ^ 2 * (x * z) + c ^ 2 * (x * y)) := by
    nlinarith [mul_nonneg hz0.le (sq_nonneg (a * y - b * x)), mul_nonneg hy0.le (sq_nonneg (a * z - c * x)), mul_nonneg hx0.le (sq_nonneg (b * z - c * y))]
  rw [hS] at key
  have key2 : (a + b + c) ^ 2 ≤ x + y + z := le_of_mul_le_mul_right key (by positivity)
  rw [Real.le_sqrt (by positivity) (by linarith)]
  nlinarith [mul_nonneg hb0 (by linarith : (0:ℝ) ≤ 2 * a + 2 * c + b)]
