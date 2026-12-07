import OMAStatements.S_mse_1542968
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1542968.main := by
  intro A B hA hB hBA
  have hC0 : 0 ≤ Real.sqrt (A ^ 2 - B) := Real.sqrt_nonneg _
  have hC2 : Real.sqrt (A ^ 2 - B) ^ 2 = A ^ 2 - B := Real.sq_sqrt (by linarith)
  have hCA : Real.sqrt (A ^ 2 - B) ≤ A := by nlinarith
  have hp := Real.sq_sqrt (show 0 ≤ (A + Real.sqrt (A ^ 2 - B)) / 2 by linarith)
  have hq := Real.sq_sqrt (show 0 ≤ (A - Real.sqrt (A ^ 2 - B)) / 2 by linarith)
  have hpq : Real.sqrt ((A + Real.sqrt (A ^ 2 - B)) / 2) * Real.sqrt ((A - Real.sqrt (A ^ 2 - B)) / 2) = Real.sqrt B / 2 := by
    rw [← Real.sqrt_mul (by linarith)]
    have e : (A + Real.sqrt (A ^ 2 - B)) / 2 * ((A - Real.sqrt (A ^ 2 - B)) / 2) = (Real.sqrt B / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hB]
      linear_combination (-1 / 4 : ℝ) * hC2
    rw [e]
    exact Real.sqrt_sq (by positivity)
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg ((A + Real.sqrt (A ^ 2 - B)) / 2)) (Real.sqrt_nonneg ((A - Real.sqrt (A ^ 2 - B)) / 2)))]
  congr 1
  linear_combination (-1 : ℝ) * hp + (-1 : ℝ) * hq + (-2 : ℝ) * hpq
