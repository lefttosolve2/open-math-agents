import OMAStatements.S_mse_4579514
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4579514.main := by
  intro R _ a b n
  rw [mul_comm]
  exact (geom_sum₂_mul a b n).symm
