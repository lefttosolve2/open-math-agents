import OMAStatements.S_mse_1971626

open OMA.S_mse_1971626

theorem OMA.solution : type_of% @OMA.S_mse_1971626.main := by
  intro n hn huniq
  by_contra h4
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨k, hk⟩ := he
    have hkodd : Odd k := by
      by_contra hko
      have hke : Even k := (Nat.even_or_odd k).resolve_right hko
      obtain ⟨j, hj⟩ := hke
      apply h4
      use j
      omega
    have hcop : Nat.Coprime 2 k := Nat.coprime_two_left.mpr hkodd
    have hn2 : n = 2 * k := by omega
    have htot : k.totient = n.totient := by
      rw [hn2, Nat.totient_mul hcop, Nat.totient_two, one_mul]
    have heq := huniq k htot
    omega
  · have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr ho
    have htot : (2 * n).totient = n.totient := by
      rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
    have heq := huniq (2 * n) htot
    omega
