import OMAStatements.S_mo_219550

theorem OMA.solution : type_of% @OMA.S_mo_219550.main := by
  constructor
  · intro d hd h5 h7
    have h3 : 3 ∣ d := by
      by_contra hn
      have hmod : d % 3 = 1 ∨ d % 3 = 2 := by omega
      rcases hmod with h | h
      · have hdiv : 3 ∣ 5+d := by omega
        have heq := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) h5).mp hdiv
        omega
      · have hdiv : 3 ∣ 7+d := by omega
        have heq := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) h7).mp hdiv
        omega
    have h2 : 2 ∣ d := even_iff_two_dvd.mp hd
    omega
  · norm_num