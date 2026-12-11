import OMAStatements.S_mse_2708964
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2708964.main := by
  intro p n hp
  haveI := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card, ZMod.pow_card]
  ring
