import OMAStatements.S_mse_1330815
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1330815.main := by
  intro x
  linarith [Real.add_one_le_exp x]
