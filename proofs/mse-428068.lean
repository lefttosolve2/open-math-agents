import OMAStatements.S_mse_428068
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_428068.main := by
  intro n A R L h1 h2
  calc L = L * (A * R) := by rw [h1, mul_one]
    _ = L * A * R := by rw [mul_assoc]
    _ = R := by rw [h2, one_mul]
