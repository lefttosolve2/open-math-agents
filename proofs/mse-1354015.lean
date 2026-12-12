import OMAStatements.S_mse_1354015
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1354015.main := by
  intro H
  have := H 500 1000 51 100 0 1 1 10000 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this
