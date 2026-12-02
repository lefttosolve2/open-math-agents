import OMAStatements.S_mse_734642
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_734642.main := by
  intro n
  have h := Nat.sub_dvd_pow_sub_pow 9 1 n
  rw [pow_mul]
  simpa using h
