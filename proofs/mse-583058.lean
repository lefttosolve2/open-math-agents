import OMAStatements.S_mse_583058
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_583058.main := by
  intro x y hy h
  exact Nat.le_of_dvd hy h
