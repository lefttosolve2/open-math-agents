import OMAStatements.S_mse_688874
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_688874.main := by
  intro h
  have h4 := (h 4 2).mpr (by norm_num)
  omega
