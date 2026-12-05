import OMAStatements.S_mse_1230691
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1230691.main := by
  intro a h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h
  push_cast at hz
  have key : ∀ x : ZMod 5, (x + 1) ^ 3 - x ^ 3 ≠ 0 := by decide
  exact key _ hz
