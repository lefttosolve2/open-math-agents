import OMAStatements.S_mo_358583

theorem OMA.solution : type_of% @OMA.S_mo_358583.main := by
  intro p hp h5
  show 1 ≤ (p ^ 2 - 1) / 24 - p * (p / 24) ∧ (p ^ 2 - 1) / 24 - p * (p / 24) ≤ p - 1 ∧
    p ∣ 24 * ((p ^ 2 - 1) / 24 - p * (p / 24)) + 1 ∧
    ∀ y : ℕ, 1 ≤ y → y < (p ^ 2 - 1) / 24 - p * (p / 24) → ¬ p ∣ 24 * y + 1
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have h3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  have hsq : p ^ 2 = 24 * (p * (p / 24)) + p * (p % 24) := by
    have e : p = 24 * (p / 24) + p % 24 := (Nat.div_add_mod p 24).symm
    calc p ^ 2 = p * (24 * (p / 24) + p % 24) := by rw [← e, pow_two]
      _ = 24 * (p * (p / 24)) + p * (p % 24) := by ring
  have hmod : (p * (p % 24)) % 24 = 1 := by
    have hc : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨ p % 24 = 13 ∨ p % 24 = 17
        ∨ p % 24 = 19 ∨ p % 24 = 23 := by omega
    rw [Nat.mul_mod, Nat.mod_mod]
    rcases hc with h | h | h | h | h | h | h | h <;> rw [h]
  have hge : p ≤ p * (p % 24) := Nat.le_mul_of_pos_right p (by omega)
  have hle : p * (p % 24) ≤ p * 23 := Nat.mul_le_mul_left p (by omega)
  have hkey : 24 * ((p ^ 2 - 1) / 24 - p * (p / 24)) + 1 = p * (p % 24) := by
    generalize p * (p % 24) = S at hsq hmod hge hle ⊢
    generalize p * (p / 24) = M at hsq ⊢
    generalize p ^ 2 = P at hsq ⊢
    omega
  obtain ⟨x, hx⟩ : ∃ x, x = (p ^ 2 - 1) / 24 - p * (p / 24) := ⟨_, rfl⟩
  rw [← hx] at hkey ⊢
  refine ⟨by omega, by omega, ⟨p % 24, hkey⟩, ?_⟩
  intro y hy hyx hdvd
  have hd : p ∣ (24 * x + 1) - (24 * y + 1) := Nat.dvd_sub ⟨p % 24, hkey⟩ hdvd
  have e : (24 * x + 1) - (24 * y + 1) = (2 ^ 3 * 3) * (x - y) := by omega
  rw [e] at hd
  have c2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have c3 : Nat.Coprime p 3 := (Nat.coprime_primes hp Nat.prime_three).mpr (by omega)
  have c24 : Nat.Coprime p (2 ^ 3 * 3) := Nat.Coprime.mul_right (c2.pow_right 3) c3
  have hd2 : p ∣ x - y := c24.dvd_of_dvd_mul_left hd
  have := Nat.le_of_dvd (by omega) hd2
  omega
