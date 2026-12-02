import OMAStatements.S_mse_150279
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_150279.main := by
  intro p hp a
  haveI := Fact.mk hp
  refine (ZMod.intCast_eq_intCast_iff _ _ p).mp ?_
  push_cast
  exact ZMod.pow_card _
