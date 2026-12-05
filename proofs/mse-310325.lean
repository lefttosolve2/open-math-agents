import OMAStatements.S_mse_310325
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_310325.main := by
  intro E _ _ _
  exact not_differentiableAt_norm_zero E
