import OMAReductions.R_oeis_a376337_R1

theorem OMA.solution : OMA.R_oeis_a376337_R1.H1 := by
  rintro k ⟨hk1, h⟩ hp
  rw [Nat.totient_prime hp, Nat.cast_sub hk1, Nat.cast_one] at h
  have hnat : k + 1 = 2 * (k + 1).totient := by
    exact_mod_cast (by push_cast; linarith : ((k + 1 : ℕ) : ℚ) = ((2 * (k + 1).totient : ℕ) : ℚ))
  obtain ⟨a, r, hr, heq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.add_one_ne_zero k)
  rw [heq, Nat.totient_mul ((Nat.coprime_two_left.2 hr).pow_left a)] at hnat
  rcases a with _ | a
  · obtain ⟨t, rfl⟩ := hr
    rw [pow_zero, Nat.totient_one, one_mul] at hnat
    omega
  · rw [Nat.totient_prime_pow_succ Nat.prime_two] at hnat
    have hr1 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (a + 1))
      (by rw [hnat]; ring : 2 ^ (a + 1) * r = 2 ^ (a + 1) * r.totient)
    have hr2 : r = 1 := by
      by_contra hne
      obtain ⟨t, rfl⟩ := hr
      have := Nat.totient_lt (2 * t + 1) (by omega)
      omega
    exact ⟨hp, a + 1, by rw [hr2, mul_one] at heq; omega⟩
