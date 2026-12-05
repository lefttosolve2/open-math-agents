import OMAStatements.S_mse_2211655
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2211655.main := by
  intro α β f hf A
  exact Set.image_compl_eq hf
