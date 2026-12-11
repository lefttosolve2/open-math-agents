import OMAStatements.S_mse_2000175
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2000175.main := by
  intro n
  simpa using Nat.sub_dvd_pow_sub_pow 13 4 n
