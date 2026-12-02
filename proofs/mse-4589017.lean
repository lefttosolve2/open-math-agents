import OMAStatements.S_mse_4589017
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4589017.main := by
  intro X G _ _ _ _ f g hf hg
  exact hf.mul hg
