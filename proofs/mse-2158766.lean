import OMAStatements.S_mse_2158766
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2158766.main := by
  intro a
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
  push_cast
  have key : ∀ b : ZMod 7, b ^ 15 - b ^ 3 = 0 := by decide
  exact key _
