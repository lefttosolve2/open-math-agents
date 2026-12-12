import OMAStatements.S_mse_2400047
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2400047.main := by
  intro x h
  rcases lt_abs.mp h with h1 | h1 <;> nlinarith
