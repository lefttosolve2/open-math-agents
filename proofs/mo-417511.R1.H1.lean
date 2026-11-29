import OMAReductions.R_mo_417511_R1

-- Step mo-417511.R1.H1: hypothesis H1 of reduction mo-417511.R1
-- Credit: @victoryahk
-- H1 := ∀ n : ℕ, 4 ≤ n → Even n → ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ n.totient ≤ m.totient
-- Proof: for even n = 2k we have φ(n) ≤ k, and Bertrand gives a prime p with k < p ≤ 2k = n;
-- p ≠ n because n is even and at least 4, so p < n and φ(p) = p - 1 ≥ k ≥ φ(n).

theorem OMA.solution : OMA.R_mo_417511_R1.H1 := by
  intro n hn hev
  obtain ⟨k, rfl⟩ := hev
  have hk : 2 ≤ k := by omega
  -- φ(2k) ≤ k, from φ(n) + n / minFac n ≤ n with minFac n = 2
  have hmin : (k + k).minFac = 2 := by
    rw [Nat.minFac_eq_two_iff]
    exact ⟨k, by ring⟩
  have htot : (k + k).totient ≤ k := by
    have h := OMA.R_mo_417511_R1.totient_add_div_minFac_le (k + k) (by omega)
    rw [hmin] at h
    have : (k + k) / 2 = k := by omega
    omega
  obtain ⟨p, hp, hkp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  have hpne : p ≠ k + k := by
    intro h
    subst h
    have h2 : 2 ∣ k + k := ⟨k, by ring⟩
    rcases (Nat.Prime.eq_one_or_self_of_dvd hp 2 h2) with h | h <;> omega
  refine ⟨p, hp.one_lt.le, by omega, ?_⟩
  rw [Nat.totient_prime hp]
  omega
