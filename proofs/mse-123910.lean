import OMAStatements.S_mse_123910
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_123910.main := by
  intro p hp a b
  haveI := Fact.mk hp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  rw [ZMod.pow_card, ZMod.pow_card]
  ring
