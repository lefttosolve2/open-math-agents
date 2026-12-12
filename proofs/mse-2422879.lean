import OMAStatements.S_mse_2422879
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2422879.main := by
  intro n h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr h
  push_cast at hz
  have key : ∀ x : ZMod 7, x ^ 2 + 4 ≠ 0 := by decide
  exact key _ hz
