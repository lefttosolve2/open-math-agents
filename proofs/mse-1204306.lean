import OMAStatements.S_mse_1204306
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1204306.main := by
  intro n
  have key : ((n ^ 3 + 11 * n : ℕ) : ZMod 6) = 0 := by
    push_cast
    generalize (n : ZMod 6) = b
    revert b
    decide
  exact (ZMod.natCast_eq_zero_iff _ _).1 key
