import OMAStatements.S_mo_434832

theorem OMA.solution : type_of% @OMA.S_mo_434832.main := by
  intro n a
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_totient a)
