import OMAStatements.S_mse_1423667
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1423667.main := by
  intro n _
  simpa using Nat.sub_dvd_pow_sub_pow 8 3 n
