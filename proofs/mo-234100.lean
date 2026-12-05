import OMAStatements.S_mo_234100
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234100.main := by
  intro p hp
  refine ⟨?_, ZMod.natCast_self p, ?_⟩
  · rintro B hB ⟨a, ha1, haB, ha0⟩
    have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp ha0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  · haveI : Fact (1 < p) := ⟨hp⟩
    exact one_ne_zero
