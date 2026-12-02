import OMAStatements.S_mse_818436
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_818436.main := by
  intro P Q hp hq h
  exact hq (h hp)
