import OMAStatements.S_mse_69082
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_69082.main := by
  intro n A B h
  have h1 : (A - 1) * (B - 1) = 1 := by
    calc (A - 1) * (B - 1) = A * B - A - B + 1 := by noncomm_ring
      _ = 1 := by rw [h]; abel
  have h2 : (B - 1) * (A - 1) = 1 := by
    first
      | exact mul_eq_one_comm.mp h1
      | exact Matrix.mul_eq_one_comm.mp h1
  have h3 : B * A - B - A + 1 = 1 := by
    calc B * A - B - A + 1 = (B - 1) * (A - 1) := by noncomm_ring
      _ = 1 := h2
  calc A * B = A + B := h
    _ = (1 : Matrix (Fin n) (Fin n) ℝ) + B + A - 1 := by abel
    _ = (B * A - B - A + 1) + B + A - 1 := by rw [h3]
    _ = B * A := by abel
