import OMAStatements.S_mse_4780628
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4780628.main := by
  intro x y h
  have a1 := le_abs_self (1 - x)
  have a2 := le_abs_self (1 - y)
  have a3 := le_abs_self x
  have a4 := le_abs_self y
  linarith
