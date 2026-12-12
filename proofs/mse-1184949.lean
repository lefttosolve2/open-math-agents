import OMAStatements.S_mse_1184949
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1184949.main := by
  intro R _ P hP
  haveI := hP
  exact Ideal.isPrime_map_C_of_isPrime
