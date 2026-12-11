import OMAStatements.S_mse_383724
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_383724.main := by
  intro n x
  have e1 : n * x = (n + 1) * x - x := by ring
  have e2 : (n + 2) * x = (n + 1) * x + x := by ring
  rw [e1, e2, Real.sin_sub, Real.sin_add]
  ring
