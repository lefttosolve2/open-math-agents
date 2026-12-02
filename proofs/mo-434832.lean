import OMAStatements.S_mo_434832

theorem OMA.solution : type_of% @OMA.S_mo_434832.main := by
  intro n a
  cases n with
  | zero =>
    exact dvd_zero _
  | succ n =>
    let : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
    rw [← ZMod.card_units_eq_totient]
    exact orderOf_dvd_card
