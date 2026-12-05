import OMAStatements.S_mse_413414
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_413414.main := by
  intro n A B P hP h
  rw [h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.one_mul]
