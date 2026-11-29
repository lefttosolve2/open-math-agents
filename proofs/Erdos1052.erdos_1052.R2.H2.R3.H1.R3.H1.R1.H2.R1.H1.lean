import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R1.H2.R1
-- Credit: @diesimones
-- H1 := ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →     (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =       (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →     S.card ≤ a + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1_H2_R1.H1 := by
  intro c a S hc ha hS h
  have h2b : 2 ∣ 2 ^ a * c := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
  have hodd : ∀ p ∈ S, Nat.Coprime 2 p := by
    intro p hp
    obtain ⟨hpp, hnd⟩ := hS p hp
    apply (Nat.coprime_primes Nat.prime_two hpp).mpr
    rintro rfl
    exact hnd h2b
  have hP : Nat.Coprime 2 (∏ p ∈ S, p) := Nat.Coprime.prod_right hodd
  have hC : Nat.Coprime 2 c := Nat.coprime_two_left.mpr hc
  have hcop : Nat.Coprime (2 ^ S.card) (c * ∏ p ∈ S, p) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.mul_right hC hP)
  have hdS : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have := hodd p hp
    rw [Nat.coprime_two_left] at this
    rw [add_comm, ← even_iff_two_dvd]
    exact this.add_one
  have hd : 2 ^ S.card ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have e : 2 ^ (a + 1) * (c * ∏ p ∈ S, p) = 2 * (2 ^ a * c) * ∏ p ∈ S, p := by ring
    rw [e, ← h]
    exact Dvd.dvd.mul_left hdS _
  have := hcop.dvd_of_dvd_mul_right hd
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp this


