import OMAStatements.S_mse_725068
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_725068.main := by
  intro a b ha hb
  rw [abs_lt] at ha hb
  have p1 : (0 : ℝ) < (1 - a) * (1 - b) := mul_pos (by linarith) (by linarith)
  have p2 : (0 : ℝ) < (1 + a) * (1 + b) := mul_pos (by linarith) (by linarith)
  have hpos : 0 < 1 + a * b := by nlinarith
  rw [abs_of_pos hpos, div_lt_one hpos, abs_lt]
  constructor <;> nlinarith
