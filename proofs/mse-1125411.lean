import OMAStatements.S_mse_1125411
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1125411.main := by
  intro p hp
  haveI := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card]
  ring
