import OMAStatements.S_mse_1624012
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1624012.main := by
  intro G _ h a b
  have h1 : a * (b * a) * b = a * (a * b) * b := by
    simpa [sq, mul_assoc] using h a b
  exact (mul_left_cancel (mul_right_cancel h1)).symm
