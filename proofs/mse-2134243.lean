import OMAStatements.S_mse_2134243
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2134243.main := by
  intro m _ h
  have h7 : 7 ∣ 10 ^ m := by omega
  have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 7) h7
  norm_num at this
