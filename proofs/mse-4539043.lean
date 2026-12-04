import OMAStatements.S_mse_4539043
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4539043.main := by
  intro x
  have h := neg_abs_le (x - 6)
  nlinarith [sq_nonneg (x - 1 / 2)]
