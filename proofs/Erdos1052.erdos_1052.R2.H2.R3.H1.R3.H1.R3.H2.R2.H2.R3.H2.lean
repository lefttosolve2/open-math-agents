import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2_H2_R3

theorem L1 : ∀ (a c : ℕ), Odd c → 0 < a → (2 ^ a * c).factorization 2 = a := by
  intro a c hc _ha
  have hc1 : c % 2 = 1 := Nat.odd_iff.mp hc
  have hc0 : c ≠ 0 := by
    intro h
    rw [h] at hc1
    simp at hc1
  have h2c : ¬ 2 ∣ c := by
    intro h
    omega
  rw [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hc0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h2c, Nat.add_zero,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_same]

theorem L2 : ∀ (a c : ℕ), Odd c → 0 < a → 2 ∈ (2 ^ a * c).primeFactors := by
  intro a c hc ha
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hc
    omega
  rw [Nat.mem_primeFactors]
  exact ⟨Nat.prime_two, Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c,
    mul_ne_zero (pow_ne_zero _ two_ne_zero) hc0⟩

theorem L3 : ∀ (a c : ℕ), Odd c → 0 < a → 2 ^ a + 1 ∣ ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) := by
  intro a c hc ha
  have h := Finset.dvd_prod_of_mem (fun p => 1 + p ^ (2 ^ a * c).factorization p) (L2 a c hc ha)
  have h2 : 2 ^ a + 1 ∣ 1 + 2 ^ (2 ^ a * c).factorization 2 :=
    ⟨1, by rw [L1 a c hc ha, mul_one, add_comm]⟩
  exact h2.trans h

theorem L4 : ∀ (a m : ℕ), 0 < a → 2 ^ a + 1 ∣ 2 * 2 ^ a * m → 2 ^ a + 1 ∣ m := by
  intro a m ha h
  have hev : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have hnd : ¬ 2 ∣ 2 ^ a + 1 := by
    intro h'
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right hev).mp h'
    exact absurd (Nat.dvd_one.mp h1) (by norm_num)
  have h2 : Nat.Coprime 2 (2 ^ a + 1) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd
  have hc : Nat.Coprime (2 * 2 ^ a) (2 ^ a + 1) :=
    Nat.Coprime.mul h2 (Nat.Coprime.pow_left a h2)
  exact hc.symm.dvd_of_dvd_mul_left h

theorem L5 : ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) → (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) → 2 ^ a + 1 ∣ c * (∏ p ∈ S, p) := by
  intro c a S hc ha hS heq
  have h1 : 2 ^ a + 1 ∣ (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) :=
    Dvd.dvd.mul_right (L3 a c hc (by omega)) _
  rw [heq] at h1
  have h2 : 2 ^ a + 1 ∣ 2 * 2 ^ a * (c * ∏ p ∈ S, p) := by
    have e : 2 * 2 ^ a * (c * ∏ p ∈ S, p) = 2 * (2 ^ a * c) * ∏ p ∈ S, p := by ring
    rw [e]
    exact h1
  exact L4 a _ (by omega) h2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2_H2_R3.H2 := by
  intro c a S hc ha hS heq
  exact L5 c a S hc ha hS heq
