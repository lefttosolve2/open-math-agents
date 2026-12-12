import OMAStatements.S_mse_1331815
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1331815.main := by
  intro p hp n
  haveI := Fact.mk hp
  have h0 : ((n ^ p - n : ℤ) : ZMod p) = 0 := by
    push_cast
    simp [ZMod.pow_card]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
