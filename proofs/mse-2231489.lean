import OMAStatements.S_mse_2231489
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2231489.main := by
  intro n A B h
  have e1 : (A - 1) * (B - 1) = A * B - A - B + 1 := by noncomm_ring
  have h1 : (A - 1) * (B - 1) = 1 := by
    rw [e1, ← h]
    abel
  have h2 : (B - 1) * (A - 1) = 1 := mul_eq_one_comm.mp h1
  have e2 : (B - 1) * (A - 1) = B * A - B - A + 1 := by noncomm_ring
  rw [e2] at h2
  have h3 : B * A = A + B := by
    calc B * A = (B * A - B - A + 1) + A + B - 1 := by abel
      _ = A + B := by
        rw [h2]
        abel
  rw [h3]
  exact h.symm
