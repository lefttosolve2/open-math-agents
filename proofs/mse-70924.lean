import OMAStatements.S_mse_70924
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_70924.main := by
  intro G _ a b h
  exact mul_eq_one_comm.1 h
