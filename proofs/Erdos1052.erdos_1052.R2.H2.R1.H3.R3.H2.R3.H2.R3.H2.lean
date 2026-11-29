import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H2.R3.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H2.R3.H2.R3
-- Credit: @josusanmartin
-- The factor of the left product at the prime 2 is 1 + 2 ^ a; it is odd, so it divides the odd part c * ∏ p of the right side.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3_H2_R3.H2 := by
  intro c a S hc ha hS heq
  have hc0 : c ≠ 0 := by
    obtain ⟨k, hk⟩ := hc
    omega
  have hc2 : ¬ 2 ∣ c := by
    intro h
    obtain ⟨k, hk⟩ := hc
    obtain ⟨m, hm⟩ := h
    omega
  have hb0 : 2 ^ a * c ≠ 0 := Nat.mul_ne_zero (by positivity) hc0
  have hfac2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hc2]
    simp
  have hmem : 2 ∈ (2 ^ a * c).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c, hb0⟩
  have hd := Finset.dvd_prod_of_mem (fun q => 1 + q ^ (2 ^ a * c).factorization q) hmem
  simp only [hfac2] at hd
  have hd2 : 1 + 2 ^ a ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have hring : 2 ^ (a + 1) * (c * ∏ p ∈ S, p) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by ring
    rw [hring, ← heq]
    exact Dvd.dvd.mul_right hd _
  have hodd : ¬ 2 ∣ 1 + 2 ^ a := by
    obtain ⟨m, hm⟩ := (Nat.even_pow.mpr ⟨even_two, by omega⟩ : Even (2 ^ a))
    omega
  have hcop : Nat.Coprime (1 + 2 ^ a) (2 ^ (a + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd).symm
  rw [add_comm]
  exact hcop.dvd_of_dvd_mul_left hd2
