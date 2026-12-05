import OMAStatements.S_mse_867613
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_867613.main := by
  intro m
  apply (ZMod.natCast_eq_zero_iff _ 49).mp
  push_cast
  rw [pow_add, pow_mul, pow_mul, show (3 : ZMod 49) ^ 4 = 32 from rfl, show (2 : ZMod 49) ^ 5 = 32 from rfl]
  rw [show (5 : ZMod 49) * ((32 : ZMod 49) ^ m * 3 ^ 2) + 53 * 32 ^ m = 98 * 32 ^ m by ring]
  rw [show (98 : ZMod 49) = 0 from rfl, zero_mul]
