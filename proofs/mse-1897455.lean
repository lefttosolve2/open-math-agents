import OMAStatements.S_mse_1897455
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1897455.main := by
  intro n A B h1 h2
  have hA : A * A = A := by
    calc A * A = A * (B * A) := by rw [h2]
    _ = A * B * A := (mul_assoc _ _ _).symm
    _ = B * A := by rw [h1]
    _ = A := h2
  have hB : B * B = B := by
    calc B * B = B * (A * B) := by rw [h1]
    _ = B * A * B := (mul_assoc _ _ _).symm
    _ = A * B := by rw [h2]
    _ = B := h1
  rw [sq, sq, hA, hB]
