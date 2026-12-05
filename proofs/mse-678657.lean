import OMAStatements.S_mse_678657
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_678657.main := by
  intro n
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp
  push_cast
  rw [pow_add, pow_mul]
  have e1 : (6 : ZMod 17) ^ 3 = 29 := by decide
  have e2 : (6 : ZMod 17) ^ 2 = 2 := by decide
  rw [e1, e2]
  ring
