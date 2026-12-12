import OMAStatements.S_mse_1015290
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1015290.main := by
  intro n a x hx
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a x
  rw [hx, mul_one] at h
  linarith
