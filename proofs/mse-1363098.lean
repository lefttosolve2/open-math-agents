import OMAStatements.S_mse_1363098
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1363098.main := by
  intro f hf
  first
    | exact hf.comp_of_eq continuous_mul.continuousAt (by simp)
    | exact ContinuousAt.comp (by simpa using hf) continuous_mul.continuousAt
