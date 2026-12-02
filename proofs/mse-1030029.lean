import OMAStatements.S_mse_1030029
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1030029.main := by
  intro α β F hF B
  exact hF.image_preimage B
