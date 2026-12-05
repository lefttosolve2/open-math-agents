import OMAStatements.S_mse_4708973
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4708973.main := by
  rintro n (h | h)
  · nlinarith
  · nlinarith
