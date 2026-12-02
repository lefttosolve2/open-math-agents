import OMAStatements.S_mse_2523392
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2523392.main := by
  intro n _
  have h := Nat.sub_dvd_pow_sub_pow 8 3 n
  rw [pow_mul]
  simpa using h
