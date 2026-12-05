import OMAStatements.S_mse_2970079
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2970079.main := by
  intro p a hp
  haveI := Fact.mk hp
  constructor
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [ZMod.wilsons_lemma, ZMod.pow_card]
    ring
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [ZMod.wilsons_lemma, ZMod.pow_card]
    ring
