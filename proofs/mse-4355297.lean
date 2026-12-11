import OMAStatements.S_mse_4355297
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4355297.main := by
  have h := Real.log_two_lt_d9
  have e : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hs : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [e]
  norm_num at h
  linarith
