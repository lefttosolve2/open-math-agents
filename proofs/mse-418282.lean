import OMAStatements.S_mse_418282
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_418282.main := by
  intro x hx h
  have hpos : 0 < 3 * x - 2 := by linarith
  have he : Real.exp (x / 2) = 3 * x - 2 := by
    rw [show x / 2 = Real.log (3 * x - 2) by linarith, Real.exp_log hpos]
  linarith
