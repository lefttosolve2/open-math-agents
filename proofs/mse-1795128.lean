import OMAStatements.S_mse_1795128
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1795128.main := by
  intro p a b hp
  haveI := Fact.mk hp
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.pow_card, ZMod.pow_card, pow_two, pow_mul, ZMod.pow_card, ZMod.pow_card]
