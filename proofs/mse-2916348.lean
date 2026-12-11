import OMAStatements.S_mse_2916348
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2916348.main := by
  intro a hr m h0 h1
  rw [hr m, h0, h1]
  ring
