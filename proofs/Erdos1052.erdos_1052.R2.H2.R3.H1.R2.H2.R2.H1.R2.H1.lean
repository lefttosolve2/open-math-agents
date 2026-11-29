import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H1_R2

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R2.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R2.H1.R2
-- Credit: @diesimones
-- H1 := ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →     (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =       (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →     2 ^ a + 1 ∣ c * (∏ p ∈ S, p)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H1_R2.H1 := by
  intro c a S hc ha hS h
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hb0 : 2 ^ a * c ≠ 0 := Nat.mul_ne_zero (by positivity) hc0
  have hc2 : ¬ 2 ∣ c := fun h2 => (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr h2)
  have hf2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hc2, add_zero]
  have h2mem : 2 ∈ (2 ^ a * c).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _, hb0⟩
  have hd1 : 1 + 2 ^ a ∣ ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) := by
    have := Finset.dvd_prod_of_mem (fun p => 1 + p ^ (2 ^ a * c).factorization p) h2mem
    simp only [hf2] at this
    exact this
  have hd2 : 1 + 2 ^ a ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have e : 2 ^ (a + 1) * (c * ∏ p ∈ S, p) = 2 * (2 ^ a * c) * ∏ p ∈ S, p := by ring
    rw [e, ← h]
    exact Dvd.dvd.mul_right hd1 _
  have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have hcop : Nat.Coprime (1 + 2 ^ a) (2 ^ (a + 1)) := by
    apply Nat.Coprime.pow_right
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  rw [Nat.add_comm]
  exact hcop.dvd_of_dvd_mul_left hd2


