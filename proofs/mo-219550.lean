import OMAStatements.S_mo_219550

open OMA.S_mo_219550

theorem OMA.solution : type_of% @OMA.S_mo_219550.main := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  intro d heven hp5 hp7
  have h2 : 2 ∣ d := even_iff_two_dvd.mp heven
  have h3 : 3 ∣ d := by
    have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2'
    · exact Nat.dvd_of_mod_eq_zero h0
    · have hdvd : 3 ∣ 5 + d := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hp5.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega
    · have hdvd : 3 ∣ 7 + d := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hp7.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega
  omega
