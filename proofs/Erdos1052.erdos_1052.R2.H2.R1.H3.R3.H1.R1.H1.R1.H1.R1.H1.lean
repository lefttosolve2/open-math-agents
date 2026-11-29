import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R1.H1.R1.H1.R1.H1: distinct primes dividing 2 ^ a + 1 have their product dividing it and each is at least 2 a + 1; for odd a the prime 3 is an extra factor; for even a each prime is 1 mod 4

namespace OMA.P_Erdos1052_primset

-- Distinct primes dividing 2 ^ a + 1 have their product dividing it; each is at least 2 a + 1; for odd a the prime 3 is an extra factor; for even a each is 1 mod 4.
theorem primset : ∀ a : ℕ, 5 ≤ a → ∀ T : Finset ℕ,
    (∀ p ∈ T, p.Prime ∧ p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧
      2 * a ∣ p - 1 ∧ 2 * a + 1 ≤ p) →
    ((∏ p ∈ T, p) ∣ 2 ^ a + 1 ∧ (2 * a + 1) ^ T.card ≤ 2 ^ a + 1) ∧
    (Odd a → 3 ∣ 2 ^ a + 1 ∧ 3 ∉ T ∧ 3 * (2 * a + 1) ^ T.card ≤ 2 ^ a + 1) ∧
    (Even a → ∀ p ∈ T, p % 4 = 1 ∧ (1 + p).factorization 2 = 1) := by
  intro a ha T hT
  have hpos : 0 < 2 ^ a + 1 := Nat.succ_pos _
  have hdv : (∏ p ∈ T, p) ∣ 2 ^ a + 1 :=
    Finset.prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (hT p hp).1) (fun p hp => (hT p hp).2.1)
  have hpw : (2 * a + 1) ^ T.card ≤ ∏ p ∈ T, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hT p hp).2.2.2.2)
  refine ⟨⟨hdv, hpw.trans (Nat.le_of_dvd hpos hdv)⟩, ?_, ?_⟩
  · intro hodd
    have h3 : 3 ∣ 2 ^ a + 1 := by
      have h := Odd.nat_add_dvd_pow_add_pow 2 1 hodd
      rw [one_pow] at h
      exact h
    have h3T : 3 ∉ T := by
      intro h
      have := (hT 3 h).2.2.2.2
      omega
    refine ⟨h3, h3T, ?_⟩
    have hdv3 : (∏ p ∈ insert 3 T, p) ∣ 2 ^ a + 1 := by
      apply Finset.prod_primes_dvd
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact Nat.prime_iff.mp Nat.prime_three
        · exact Nat.prime_iff.mp (hT p hp).1
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact h3
        · exact (hT p hp).2.1
    rw [Finset.prod_insert h3T] at hdv3
    exact (Nat.mul_le_mul_left 3 hpw).trans (Nat.le_of_dvd hpos hdv3)
  · rintro ⟨j, hj⟩ p hp
    obtain ⟨hpp, -, -, ⟨c, hc⟩, hle⟩ := hT p hp
    have h4 : p - 1 = 4 * (j * c) := by
      rw [hc, hj]
      ring
    have hp4 : p % 4 = 1 := by omega
    refine ⟨hp4, ?_⟩
    have hp1 : 1 + p ≠ 0 := by omega
    have hge := (Nat.prime_two.dvd_iff_one_le_factorization hp1).mp (by omega)
    have hlt : ¬ 2 ≤ (1 + p).factorization 2 := by
      intro h2
      have h4d := (Nat.prime_two.pow_dvd_iff_le_factorization hp1).mpr h2
      have e4 : (2 : ℕ) ^ 2 = 4 := by norm_num
      rw [e4] at h4d
      omega
    omega

end OMA.P_Erdos1052_primset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.P_Erdos1052_primset.primset
