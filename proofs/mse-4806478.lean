import OMAStatements.S_mse_4806478
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4806478.main := by
  intro n
  simpa using Nat.sub_dvd_pow_sub_pow 4 1 n
