import OMAStatements.S_mse_1955034
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1955034.main := by
  intro a b h
  have e : b ^ 2 = a ^ 2 - (a + b) * (a - b) := by ring
  rw [e]
  exact dvd_sub h (dvd_mul_right _ _)
