import OMAStatements.S_mse_3554225
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3554225.main := by
  intro n
  rw [pow_mul, Nat.pow_mod]
  norm_num
