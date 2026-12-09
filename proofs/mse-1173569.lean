import OMAStatements.S_mse_1173569
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1173569.main := by
  intro n
  apply (ZMod.natCast_eq_zero_iff _ 5).mp
  push_cast
  rw [pow_add, pow_mul, show (7 : ZMod 5) ^ 8 = 1 from rfl, one_pow, one_mul]
  rfl
