import OMAStatements.S_mse_1456283
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1456283.main := by
  intro n A h
  have hT : A.transpose = A := by
    calc A.transpose = (A * A.transpose).transpose := by rw [h]
      _ = A * A.transpose := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = A := h
  have h2 : A * A = A := by
    rw [hT] at h
    exact h
  rw [pow_succ, pow_two, h2, h2]
