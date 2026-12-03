import OMAStatements.S_mse_584686
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_584686.main := by
  intro n
  have h := Nat.sub_dvd_pow_sub_pow 8 1 n
  rw [pow_mul]
  simpa using h
