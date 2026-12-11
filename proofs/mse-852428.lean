import OMAStatements.S_mse_852428
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_852428.main := by
  intro n F _ A h
  have hs : A.transpose = A := by
    calc A.transpose = (A * A.transpose).transpose := by rw [← h]
      _ = A * A.transpose := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = A := h.symm
  rw [sq]
  calc A * A = A * A.transpose := by rw [hs]
    _ = A := h.symm
