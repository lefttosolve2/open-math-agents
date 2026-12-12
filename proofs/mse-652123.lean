import OMAStatements.S_mse_652123
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_652123.main := by
  intro R _ F a h
  exact Polynomial.dvd_iff_isRoot.mpr h
