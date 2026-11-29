import OMAReductions.R_oeis_a365416_R1_H2_R1

-- Step oeis-a365416.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a365416.R1.H2.R1
-- Credit: @josusanmartin
-- The hypotheses are contradictory: p is a prime other than 3 and a is even, so p^a is 1 mod 3, hence 2k+1 = q^b is divisible by 3 and q = 3.

theorem OMA.solution : OMA.R_oeis_a365416_R1_H2_R1.H2 := by
  intro k p a q b _ hp hq _ _ h1 h2 hae hp3 hq3
  exfalso
  obtain ⟨m, rfl⟩ := hae
  have hp3' : ¬ 3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hsq : p ^ 2 % 3 = 1 := by
    have h : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rw [Nat.pow_mod]
    rcases h with h | h <;> rw [h]
  have hpow : p ^ (m + m) % 3 = 1 := by
    rw [← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow]
    all_goals norm_num
  have h3 : 3 ∣ q ^ b := by omega
  have h3q : 3 ∣ q := Nat.prime_three.dvd_of_dvd_pow h3
  exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3q).symm
