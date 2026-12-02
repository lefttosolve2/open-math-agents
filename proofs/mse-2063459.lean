import OMAStatements.S_mse_2063459
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2063459.main := by
  intro a h
  exact squeeze_zero_norm (fun n => (Real.norm_eq_abs (a n)).le) h
