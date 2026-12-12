import OMAStatements.S_mse_1336149
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1336149.main := by
  intro n A h hu
  have h1 : A * (A - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  exact (hu.mul_left_eq_zero).mp h1
