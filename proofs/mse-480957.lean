import OMAStatements.S_mse_480957
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_480957.main := by
  have hp := Real.pi_lt_d4
  have h2 : (1.4142 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h3 : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  norm_num at hp h2 h3 ⊢
  linarith
