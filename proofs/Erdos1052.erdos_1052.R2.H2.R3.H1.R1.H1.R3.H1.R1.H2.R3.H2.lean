import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R1_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R3.H1.R1.H2.R3.H2
-- Credit: @Kaarssteun

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R1_H2_R3.H2 := by
  intro c a S hc ha hS heq
  have h2c : ¬ 2 ∣ c := fun h => by
    have := Nat.odd_iff.mp hc
    omega
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact h2c (dvd_zero 2)
  have hb0 : 2 ^ a * c ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) hc0
  have hfac : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd h2c]
    simp
  have hmem : 2 ∈ (2 ^ a * c).primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c, hb0⟩
  have hdvd_u : 2 ^ a + 1 ∣
      ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) := by
    have h := Finset.dvd_prod_of_mem (fun p => 1 + p ^ (2 ^ a * c).factorization p) hmem
    rw [show 2 ^ a + 1 = 1 + 2 ^ a from add_comm _ _]
    simpa only [hfac] using h
  have h3 : 2 ^ a + 1 ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have h4 : 2 ^ a + 1 ∣
        (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
          ∏ p ∈ S, (1 + p) := Dvd.dvd.mul_right hdvd_u _
    rw [heq] at h4
    have e : 2 * (2 ^ a * c) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by ring
    rwa [e] at h4
  have hnd : ¬ 2 ∣ 2 ^ a + 1 := fun h => by
    have h5 := (Nat.dvd_add_right (dvd_pow_self 2 (by omega : a ≠ 0))).mp h
    omega
  have hcop : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd).symm
  exact hcop.dvd_of_dvd_mul_left h3
