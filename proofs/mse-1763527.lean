import OMAStatements.S_mse_1763527
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1763527.main := by
  intro n k h
  exact Nat.choose_eq_zero_of_lt h
