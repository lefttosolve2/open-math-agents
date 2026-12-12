import OMAStatements.S_mse_2542680
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2542680.main := by
  intro z
  first
    | exact abs_le.mp (Complex.abs_re_le_norm z)
    | exact abs_le.mp (Complex.abs_re_le_abs z)
    | exact abs_le.mp (by simpa using Complex.abs_re_le_abs z)
