import OMAReductions.R_oeis_a109799_R1

theorem OMA.solution : OMA.R_oeis_a109799_R1.H1 := by
  intro p hp hp3
  have h8 : 8 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide : 0 < 2) hp3
  obtain ⟨m, hm⟩ : 3 ∣ 2 ^ p + 1 := by
    simpa using (hp.odd_of_ne_two (by omega)).nat_add_dvd_pow_add_pow 2 1
  have hlen : (3 * m).primeFactorsList.length = 1 + m.primeFactorsList.length := by
    rw [(Nat.perm_primeFactorsList_mul (by norm_num : (3 : ℕ) ≠ 0) (by omega : m ≠ 0)).length_eq,
      List.length_append, Nat.primeFactorsList_prime Nat.prime_three]; rfl
  unfold OMA.S_oeis_a109799.IsChenPrime
  rw [show 2 ^ p - 1 + 2 = 3 * m by omega, show (2 ^ p + 1) / 3 = m by omega, hlen]
  refine and_congr_right fun _ => ⟨?_, fun h => Or.inr (by rw [Nat.primeFactorsList_prime h]; rfl)⟩
  rintro (h | h)
  · rcases Nat.prime_mul_iff.1 h with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
  · obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (by omega : m.primeFactorsList.length = 1)
    have hprod := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
    rw [ha, List.prod_singleton] at hprod
    rw [← hprod]
    exact Nat.prime_of_mem_primeFactorsList (by rw [ha]; simp)
