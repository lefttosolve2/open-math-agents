import OMAStatements.S_mo_492469
import Mathlib

/-! Fermat's little theorem in `ZMod p` (Mathlib's `ZMod.pow_card_sub_one_eq_one`). -/

theorem OMA.solution : type_of% @OMA.S_mo_492469.main := by
  intro p hp a ha
  haveI := Fact.mk hp
  exact ZMod.pow_card_sub_one_eq_one ha
