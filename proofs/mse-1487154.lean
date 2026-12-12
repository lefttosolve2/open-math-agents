import OMAStatements.S_mse_1487154
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1487154.main := by
  intro x z h
  simpa using dvd_sub (dvd_refl x) h
