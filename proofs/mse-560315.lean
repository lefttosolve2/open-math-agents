import OMAStatements.S_mse_560315
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_560315.main := by
  have h1 : (2.2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith [Real.pi_lt_d2]
