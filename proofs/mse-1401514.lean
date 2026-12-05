import OMAStatements.S_mse_1401514
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1401514.main := by
  intro a n ha
  first
    | exact Nat.lt_pow_self (by omega)
    | exact Nat.lt_pow_self (by omega) n
    | exact lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left ha n)
    | exact lt_of_lt_of_le (Nat.lt_two_pow n) (Nat.pow_le_pow_left ha n)
