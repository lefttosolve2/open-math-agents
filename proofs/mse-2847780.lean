import OMAStatements.S_mse_2847780
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2847780.main := by
  intro p _ n hn
  exact GaloisField.finrank p hn
