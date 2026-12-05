import OMAStatements.S_mse_1675914
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1675914.main := by
  intro x
  rw [add_comm, Real.sin_add_pi]
  ring
