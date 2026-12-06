import OMAStatements.S_mse_1971626

theorem OMA.solution : type_of% @OMA.S_mse_1971626.main := by
  intro n hn huniq
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · exact ⟨m, by ring⟩
    · have hcop : Nat.Coprime 2 (2 * m + 1) := by
        rw [Nat.coprime_two_left]
        exact ⟨m, rfl⟩
      have htot : (2 * m + 1).totient = (2 * (2 * m + 1)).totient := by
        rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
      have heq := huniq (2 * m + 1) htot
      omega
  · have hcop : Nat.Coprime 2 (2 * k + 1) := by
      rw [Nat.coprime_two_left]
      exact ⟨k, rfl⟩
    have htot : (2 * (2 * k + 1)).totient = (2 * k + 1).totient := by
      rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
    have heq := huniq (2 * (2 * k + 1)) htot
    omega
