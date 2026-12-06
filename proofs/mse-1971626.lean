import OMAStatements.S_mse_1971626

theorem OMA.solution : type_of% @OMA.S_mse_1971626.main := by
  intro n hn huniq
  by_cases h2 : 2 ∣ n
  · rcases h2 with ⟨k, rfl⟩
    by_cases hk : 2 ∣ k
    · rcases hk with ⟨j, rfl⟩
      exact ⟨j, by ring⟩
    · have hcop : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.2 hk
      have htot : (2 * k).totient = k.totient := by
        rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
      have heq : k = 2 * k := huniq k htot.symm
      omega
  · have hcop : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.2 h2
    have htot : (2 * n).totient = n.totient := by
      rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
    have heq : 2 * n = n := huniq (2 * n) htot
    omega
