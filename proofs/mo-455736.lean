import OMAStatements.S_mo_455736

theorem OMA.solution : type_of% @OMA.S_mo_455736.main := by
  intro p hp hminus hplus
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  · right
    have hmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · exact Nat.dvd_of_mod_eq_zero h0
    · have hdvd : 3 ∣ 2 * p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hplus.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega
    · have hdvd : 3 ∣ 2 * p - 1 := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hminus.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega
