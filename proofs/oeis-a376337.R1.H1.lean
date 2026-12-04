import OMAReductions.R_oeis_a376337_R1

theorem OMA.solution : OMA.R_oeis_a376337_R1.H1 := by
  intro k hk hp
  have h := hk.2
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one] at h
  have hn : k + 1 = 2 * (k + 1).totient := by
    exact_mod_cast (show (k : ℚ) + 1 = 2 * ((k + 1).totient : ℚ) by linarith)
  obtain ⟨a, r, hr, he⟩ := Nat.exists_eq_two_pow_mul_odd (n := k + 1) (by omega)
  rw [he, Nat.totient_mul ((Nat.coprime_two_left.2 hr).pow_left a)] at hn
  cases a with
  | zero =>
    simp at hn
    obtain ⟨t, ht⟩ := hr
    omega
  | succ a =>
    change 2 ^ (a + 1) * r = 2 * ((2 ^ (a + 1)).totient * r.totient) at hn
    rw [Nat.totient_prime_pow_succ Nat.prime_two] at hn
    simp only [Nat.reduceSub, mul_one, pow_succ', mul_assoc] at hn
    have ht := Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ a by positivity)
      (Nat.eq_of_mul_eq_mul_left (show 0 < (2 : ℕ) by decide) hn)
    have hr1 : r = 1 := by
      by_contra hne
      have := Nat.totient_lt r (by have := hr.pos; omega)
      omega
    rw [hr1, mul_one] at he
    exact ⟨hp, a + 1, by omega⟩
