import OMAReductions.R_oeis_a114784_R2

theorem OMA.solution : OMA.R_oeis_a114784_R2.H2 := by
  intro n hn hP
  obtain ⟨k, hk, hp⟩ := hP
  have h10 : 10 ≤ 10 ^ k := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hq : 1 ≤ (10 ^ k - 1) / 9 := by omega
  constructor
  · rintro rfl
    have h2 : OMA.S_oeis_a114784.prime 1 = 2 := by
      simp [OMA.S_oeis_a114784.prime, Nat.nth_prime_zero_eq_two]
    rw [h2] at hp
    unfold OMA.S_oeis_a114784.prefixed at hp
    have hl : (Nat.digits 10 2).length = 1 := by
      first | norm_num | simp | decide | rfl
    rw [hl] at hp
    generalize (10 ^ k - 1) / 9 = q at hp hq
    have hdvd : 2 ∣ 2 * q * 10 ^ 1 + 2 := ⟨q * 10 + 1, by ring⟩
    have hge : 2 * q * 10 ^ 1 + 2 ≥ 22 := by rw [pow_one]; omega
    rcases Nat.Prime.eq_one_or_self_of_dvd hp 2 hdvd with h | h
    · omega
    · omega
  · rintro rfl
    have h5 : OMA.S_oeis_a114784.prime 3 = 5 := by
      simp [OMA.S_oeis_a114784.prime, Nat.nth_prime_two_eq_five]
    rw [h5] at hp
    unfold OMA.S_oeis_a114784.prefixed at hp
    have hl : (Nat.digits 10 5).length = 1 := by
      first | norm_num | simp | decide | rfl
    rw [hl] at hp
    generalize (10 ^ k - 1) / 9 = q at hp hq
    have hdvd : 5 ∣ 2 * q * 10 ^ 1 + 5 := ⟨4 * q + 1, by ring⟩
    have hge : 2 * q * 10 ^ 1 + 5 ≥ 25 := by rw [pow_one]; omega
    rcases Nat.Prime.eq_one_or_self_of_dvd hp 5 hdvd with h | h
    · omega
    · omega
