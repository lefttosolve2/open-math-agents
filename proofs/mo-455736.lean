import OMAStatements.S_mo_455736

theorem OMA.solution : type_of% @OMA.S_mo_455736.main := by
  intro p hp hminus hplus
  by_cases h : p % 3 = 0
  · exact Or.inr (Nat.dvd_of_mod_eq_zero h)
  · have hcases : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hcases with h1 | h2
    · have hd : 3 ∣ 2*p+1 := by omega
      have he := hplus.eq_one_or_self_of_dvd 3 hd
      omega
    · have hd : 3 ∣ 2*p-1 := by omega
      have he := hminus.eq_one_or_self_of_dvd 3 hd
      left
      omega