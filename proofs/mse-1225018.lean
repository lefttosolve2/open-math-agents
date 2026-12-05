import OMAStatements.S_mse_1225018
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1225018.main := by
  intro n
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 45).mp
  push_cast
  have key : ∀ x : ZMod 45, 10 * x ^ 8 - 9 * x ^ 6 - x ^ 2 = 0 := by decide
  exact key _
