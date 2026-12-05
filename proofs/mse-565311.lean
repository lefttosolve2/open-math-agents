import OMAStatements.S_mse_565311
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_565311.main := by
  intro a n _
  simpa using Nat.sub_dvd_pow_sub_pow a 1 n
