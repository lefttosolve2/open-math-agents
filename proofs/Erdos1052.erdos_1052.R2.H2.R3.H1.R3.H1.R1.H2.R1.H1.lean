import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R1.H2.R1
-- Credit: @Hee-San

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1_H2_R1.H1 := by
  intro c a S hc ha hS heq
  have h2ab : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have hne : ∀ p ∈ S, p ≠ 2 := fun p hp h => (hS p hp).2 (h ▸ h2ab)
  have hdS : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    exact (odd_one.add_odd ((hS p hp).1.odd_of_ne_two (hne p hp))).two_dvd
  have h1 : 2 ^ S.card ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have := dvd_mul_of_dvd_right hdS
      (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p))
    rw [heq] at this
    have e : 2 * (2 ^ a * c) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by ring
    rw [e] at this
    exact this
  have hcop : Nat.Coprime (2 ^ S.card) (c * ∏ p ∈ S, p) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right (Nat.coprime_two_left.mpr hc)
    apply Nat.Coprime.prod_right
    intro p hp
    exact (Nat.coprime_primes Nat.prime_two (hS p hp).1).mpr (hne p hp).symm
  have h3 := hcop.dvd_of_dvd_mul_right h1
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h3
