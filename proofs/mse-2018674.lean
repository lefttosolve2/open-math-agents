import OMAStatements.S_mse_2018674
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2018674.main := by
  intro p a hp
  haveI := Fact.mk hp
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  exact ZMod.pow_card _
