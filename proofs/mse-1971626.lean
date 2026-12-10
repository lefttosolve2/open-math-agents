import OMAStatements.S_mse_1971626

theorem OMA.solution : type_of% @OMA.S_mse_1971626.main := by
  intro n hn huniq
  by_contra h4
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | hodd
  · -- n = 2k with k odd
    have hk' : n = 2 * k := by omega
    have hkodd : Odd k := by
      rcases Nat.even_or_odd k with ⟨j, hj⟩ | ho
      · exfalso; apply h4; exact ⟨j, by omega⟩
      · exact ho
    have hcop : Nat.Coprime 2 k := (Nat.coprime_two_left).mpr hkodd
    have ht : k.totient = n.totient := by
      rw [hk', Nat.totient_mul hcop]; simp
    have := huniq k ht
    omega
  · have hcop : Nat.Coprime 2 n := (Nat.coprime_two_left).mpr hodd
    have ht : (2 * n).totient = n.totient := by
      rw [Nat.totient_mul hcop]; simp
    have := huniq (2 * n) ht
    omega
