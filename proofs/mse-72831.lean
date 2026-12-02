import OMAStatements.S_mse_72831
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_72831.main := by
  intro n h
  exact Nat.lt_factorial_self h
