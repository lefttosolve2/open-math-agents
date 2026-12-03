import OMAStatements.S_mse_1440133
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1440133.main := by
  intro b hb n
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ b - 1 by linarith) n
  rw [show 1 + (b - 1) = b by ring] at h
  linarith
