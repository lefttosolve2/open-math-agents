import OMAStatements.S_mo_234100

theorem OMA.solution : type_of% @OMA.S_mo_234100.main := by
  intro p hp
  haveI : NeZero p := ⟨by omega⟩
  haveI : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
  refine ⟨?_, ZMod.natCast_self p, one_ne_zero⟩
  intro B hB
  rintro ⟨a, ha1, haB, ha0⟩
  have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp ha0
  have hle : p ≤ a := Nat.le_of_dvd (by omega) hdvd
  omega
