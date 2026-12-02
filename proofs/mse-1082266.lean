import OMAStatements.S_mse_1082266
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1082266.main := by
  intro θ
  have h := Real.sin_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  exact h
