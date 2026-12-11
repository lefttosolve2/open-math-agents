import OMAStatements.S_mse_2165035
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2165035.main := by
  intro x y ε
  rw [abs_lt]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
