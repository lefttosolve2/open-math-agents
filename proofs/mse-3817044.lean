import OMAStatements.S_mse_3817044
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3817044.main := by
  intro n
  apply (ZMod.natCast_eq_zero_iff _ 24).mp
  push_cast
  have key : ∀ x : ZMod 24, 13 * x ^ 13 + 11 * x ^ 11 = 0 := by decide
  exact key _
