import OMAStatements.S_oeis_a224217

theorem OMA.solution : type_of% @OMA.S_oeis_a224217.main := by
  intro b hp
  by_contra hne
  have h2 : ¬ 2 ∣ b ^ 2 + 4 * b + 9 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    nlinarith
  have h3 : ¬ 3 ∣ b ^ 2 + 4 * b + 9 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    nlinarith
  have hr : b % 6 < 6 := Nat.mod_lt _ (by norm_num)
  obtain ⟨q, r, hr6, rfl⟩ : ∃ q r, r < 6 ∧ b = 6 * q + r := ⟨b / 6, b % 6, hr, (Nat.div_add_mod b 6).symm⟩
  have hmod : (6 * q + r) % 6 = r := by omega
  rw [hmod] at hne
  interval_cases r
  · exact h3 ⟨12 * q ^ 2 + 8 * q + 3, by ring⟩
  · exact h2 ⟨18 * q ^ 2 + 18 * q + 7, by ring⟩
  · exact h3 ⟨12 * q ^ 2 + 16 * q + 7, by ring⟩
  · exact h2 ⟨18 * q ^ 2 + 30 * q + 15, by ring⟩
  · exact hne rfl
  · exact h2 ⟨18 * q ^ 2 + 42 * q + 27, by ring⟩
