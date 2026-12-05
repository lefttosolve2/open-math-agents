import OMAStatements.S_mse_2411862
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2411862.main := by
  intro n
  have key : (((5 * n ^ 3 + 7 * n ^ 5 : ℤ)) : ZMod 12) = 0 := by
    push_cast
    generalize (n : ZMod 12) = b
    revert b
    decide +kernel
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).1 key
  exact_mod_cast this
