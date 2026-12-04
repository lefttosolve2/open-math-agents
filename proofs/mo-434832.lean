import OMAStatements.S_mo_434832
import Mathlib

-- Lagrange: the order of a unit divides the size of the unit group, which is the
-- totient (ZMod.card_units_eq_totient). For n = 0 the totient is 0.

theorem OMA.solution : type_of% @OMA.S_mo_434832.main := by
  intro n a
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · haveI : NeZero n := ⟨h.ne'⟩
    rw [← ZMod.card_units_eq_totient n]
    exact orderOf_dvd_card
