import OMAStatements.S_mse_453442
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_453442.main := by
  intro a
  rw [← Real.sin_add, ← Real.sin_sub, show 2 * a + a = 4 * a - a by ring]
