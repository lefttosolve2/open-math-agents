import OMAStatements.S_mse_353677
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_353677.main := by
  intro n v h
  exact inner_self_eq_zero.mp (h v)
