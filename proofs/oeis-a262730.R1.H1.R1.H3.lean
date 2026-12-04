import OMAReductions.R_oeis_a262730_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a262730_R1_H1_R1.H3 := by
  intro m _ a b c hab hc hne
  have hz : (a : ZMod m) + (b : ZMod m) - (c : ZMod m) ≠ 0 := by
    intro h
    have heq : ((a + b : ℕ) : ZMod m) = (c : ZMod m) := by
      simpa only [Nat.cast_add] using sub_eq_zero.mp h
    have hmod := (ZMod.natCast_eq_natCast_iff' (a + b) c m).mp heq
    rw [Nat.mod_eq_of_lt hab, Nat.mod_eq_of_lt hc] at hmod
    exact hne hmod
  simpa only [hz, if_false, Nat.cast_zero] using
    AddChar.sum_mulShift ((a : ZMod m) + (b : ZMod m) - (c : ZMod m))
      (ZMod.isPrimitive_stdAddChar m)
