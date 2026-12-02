import OMAStatements.S_mse_1222963
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1222963.main := by
  intro a f L ha hf
  exact hf.tendsto.comp ha
