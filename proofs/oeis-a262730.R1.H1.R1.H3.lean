import OMAReductions.R_oeis_a262730_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

theorem OMA.solution : OMA.R_oeis_a262730_R1_H1_R1.H3 := by
  intro m _ a b c hab hc hne
  classical
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m)]
  have h : ((a : ZMod m) + (b : ZMod m) - (c : ZMod m)) ≠ 0 := by
    intro h0
    rw [sub_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt hab, Nat.mod_eq_of_lt hc] at h0
    exact hne h0
  simp [h]
