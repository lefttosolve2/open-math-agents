import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2

theorem L1 : ∀ (c a : ℕ) (S : Finset ℕ), 1 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) → ¬ 2 ∣ ∏ p ∈ S, p := by
  intro c a S ha hS h
  obtain ⟨p, hpS, h2p⟩ := (Nat.prime_two.prime.dvd_finset_prod_iff _).mp h
  have hp2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hpS).1).mp h2p
  apply (hS p hpS).2
  subst hp2
  have ha0 : a ≠ 0 := by omega
  exact dvd_mul_of_dvd_left (dvd_pow_self 2 ha0) c

theorem L2 : ∀ (m k : ℕ), ¬ 2 ∣ m → (2 ^ k * m).factorization 2 = k := by
  intro m k hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero 2)
  rw [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hm0, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hm, Nat.add_zero]

theorem L3 : ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 1 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) → ((2 * (2 ^ a * c)) * ∏ p ∈ S, p).factorization 2 = a + 1 := by
  intro c a S hc ha hS
  have e : (2 * (2 ^ a * c)) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by ring
  rw [e]
  apply L2
  intro h
  rcases (Nat.prime_two.dvd_mul).mp h with h | h
  · have hc' := Nat.odd_iff.mp hc
    omega
  · exact L1 c a S ha hS h

theorem L4 : ∀ (c a : ℕ), (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) ≠ 0 := by
  intro c a
  exact Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)

theorem L5 : ∀ (S : Finset ℕ), (∏ p ∈ S, (1 + p)) ≠ 0 := by
  intro S
  exact Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)

theorem L6 : ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) → (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) → (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)).factorization 2 + (∏ p ∈ S, (1 + p)).factorization 2 = a + 1 := by
  intro c a S hc ha hS hbal
  have h : ((∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p))).factorization 2 = ((2 * (2 ^ a * c)) * (∏ p ∈ S, p)).factorization 2 := by
    rw [hbal]
  rw [Nat.factorization_mul (L4 c a) (L5 S), Finsupp.add_apply, L3 c a S hc (by omega) hS] at h
  exact h

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2.H1 := by
  intro c a S hc ha hS hbal
  exact L6 c a S hc ha hS hbal
