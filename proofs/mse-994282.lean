import OMAStatements.S_mse_994282
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_994282.main := by
  intro α β f
  exact Function.bijective_iff_has_inverse
