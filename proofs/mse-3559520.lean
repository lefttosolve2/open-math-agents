import OMAStatements.S_mse_3559520
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3559520.main := by
  intro X Y f hX hf
  exact Finite.of_surjective f hf
