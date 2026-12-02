import OMAStatements.S_mse_878430
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_878430.main := by
  intro n
  have key : (((n * (n + 1) * (2 * n + 1) : ℤ)) : ZMod 6) = 0 := by
    push_cast
    generalize (n : ZMod 6) = b
    revert b
    decide
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).1 key
  exact_mod_cast this
