import OMAStatements.S_mse_1493274
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1493274.main := by
  intro c h0 h1
  apply strictMono_nat_of_lt_succ
  intro n
  show c ^ (1 / ((n : ℝ) + 1)) < c ^ (1 / (((n + 1 : ℕ) : ℝ) + 1))
  apply Real.rpow_lt_rpow_of_exponent_gt h0 h1
  push_cast
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
