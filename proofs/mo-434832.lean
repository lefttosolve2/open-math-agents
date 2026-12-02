import OMAStatements.S_mo_434832

theorem OMA.solution : type_of% @OMA.S_mo_434832.main := by
  intro n a
  cases n with
  | zero => simp
  | succ m =>
    haveI : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
    rw [← ZMod.card_units_eq_totient (m + 1)]
    exact orderOf_dvd_card
