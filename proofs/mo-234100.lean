import OMAStatements.S_mo_234100
import Mathlib

open OMA.S_mo_234100

theorem OMA.solution : type_of% @OMA.S_mo_234100.main := by
  intro p hp
  haveI : Fact (1 < p) := ⟨hp⟩
  refine ⟨fun B hB ⟨a, ha1, haB, ha⟩ => ?_, ZMod.natCast_self p, one_ne_zero⟩
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at ha
  have := Nat.le_of_dvd (by omega) ha
  omega
