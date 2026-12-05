import OMAStatements.S_mse_2120988
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2120988.main := by
  intro n
  apply (ZMod.natCast_eq_zero_iff _ 11).mp
  push_cast
  rw [pow_add, pow_add, pow_mul, pow_mul, show (3 : ZMod 11) ^ 3 = 5 from rfl, show (2 : ZMod 11) ^ 4 = 5 from rfl]
  rw [show (5 : ZMod 11) ^ n * 3 ^ 2 + 5 ^ n * 2 ^ 1 = 11 * 5 ^ n by ring]
  rw [show (11 : ZMod 11) = 0 from rfl, zero_mul]
