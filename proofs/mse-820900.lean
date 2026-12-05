import OMAStatements.S_mse_820900
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_820900.main := by
  intro p a b hp
  haveI := Fact.mk hp
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [add_pow_char]
