import OMAStatements.S_mse_1758319
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1758319.main := by
  intro n
  have h := add_pow (2 : ℕ) 1 n
  simpa using h.symm
