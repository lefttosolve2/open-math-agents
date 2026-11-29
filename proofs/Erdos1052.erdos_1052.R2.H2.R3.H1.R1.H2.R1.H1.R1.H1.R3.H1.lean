import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R1_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R1.H1.R1.H1.R3.H1
-- Credit: @Kaarssteun

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R1_H1_R3.H1 := by
  intro c a S hc ha hS heq
  have h2c : ¬ 2 ∣ c := fun h => by
    have := Nat.odd_iff.mp hc
    omega
  have hodd : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
    intro p hp
    refine ⟨(hS p hp).1, ?_⟩
    rintro rfl
    exact (hS 2 hp).2 (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c)
  have h1 : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨hpp, hp2⟩ := hodd p hp
    rcases hpp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · show 2 ∣ 1 + p
      omega
  have h2 : 2 ^ S.card ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have h3 : 2 ^ S.card ∣
        (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
          ∏ p ∈ S, (1 + p) := Dvd.dvd.mul_left h1 _
    rw [heq] at h3
    have e : 2 * (2 ^ a * c) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by ring
    rwa [e] at h3
  have hcop : Nat.Coprime (2 ^ S.card) (c * ∏ p ∈ S, p) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2c
    · apply Nat.Coprime.prod_right
      intro p hp
      obtain ⟨hpp, hp2⟩ := hodd p hp
      exact (Nat.coprime_primes Nat.prime_two hpp).mpr (Ne.symm hp2)
  have h4 : 2 ^ S.card ∣ 2 ^ (a + 1) := hcop.dvd_of_dvd_mul_right h2
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h4
