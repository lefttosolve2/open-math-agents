import OMAStatements.S_mse_15371
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_15371.main := by
  intro a n
  rw [mul_comm]
  exact (geom_sum_mul a n).symm
