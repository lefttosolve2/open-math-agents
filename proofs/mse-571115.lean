import OMAStatements.S_mse_571115
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_571115.main := by
  intro a b n hn
  first
    | exact Nat.pow_dvd_pow_iff (by omega)
    | exact pow_dvd_pow_iff (by omega)
