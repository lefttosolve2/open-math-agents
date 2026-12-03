import OMAStatements.S_mse_226569
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_226569.main := by
  intro a b
  first | exact abs_add_eq_add_abs_iff a b | exact abs_add_eq_add_abs_iff
