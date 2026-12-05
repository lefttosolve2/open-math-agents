import OMAStatements.S_mo_434832

theorem OMA.solution : type_of% @OMA.S_mo_434832.main := by
  intro n a
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · haveI : NeZero n := NeZero.of_pos h
    rw [← ZMod.card_units_eq_totient]
    exact orderOf_dvd_card
