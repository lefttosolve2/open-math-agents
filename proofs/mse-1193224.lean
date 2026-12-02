import OMAStatements.S_mse_1193224
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1193224.main := by
  intro n
  have key : (((21 * n ^ 5 + 10 * n ^ 3 + 14 * n : ℤ)) : ZMod 15) = 0 := by
    push_cast
    generalize (n : ZMod 15) = b
    revert b
    decide +kernel
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 15).1 key
  exact_mod_cast this
