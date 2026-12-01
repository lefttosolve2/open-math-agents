import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R3_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R3.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R3.H2.R1
-- Credit: @KevinBigham
-- H1 := ∀ c a : ℕ, ∀ S : Finset ℕ, Odd c → 1 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →     (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) * (∏ p ∈ S, (1 + p)) =       (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →     (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)).factorization 2       + ∑ p ∈ S, (1 + p).factorization 2 = a + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R3_H2_R1.H1 := by
  intro c a S hc ha hS heq
  have hodd : ∀ p ∈ S, ¬ 2 ∣ p := by
    intro p hp h2
    have hp' := hS p hp
    have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp'.1).mp h2
    apply hp'.2
    rw [← h]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c
  have hA : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q _ => by omega)
  have hB : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hP : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).1.ne_zero)
  have hc0 : c ≠ 0 := by
    intro h
    rw [h] at hc
    simp at hc
  have hsum : (∏ p ∈ S, (1 + p)).factorization 2 = ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finset_sum_apply]
  have hco : ¬ 2 ∣ c * ∏ p ∈ S, p := by
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h with h | h
    · exact (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr h)
    · obtain ⟨p, hp, hd⟩ := (Prime.dvd_finset_prod_iff Nat.prime_two.prime _).mp h
      exact hodd p hp hd
  have hR : ((2 * (2 ^ a * c)) * (∏ p ∈ S, p)).factorization 2 = a + 1 := by
    have e : (2 * (2 ^ a * c)) * (∏ p ∈ S, p) = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by ring
    rw [e, Nat.factorization_mul (by positivity) (mul_ne_zero hc0 hP), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hco, Nat.Prime.factorization_pow Nat.prime_two]
    simp
  have h1 : ((∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p))).factorization 2 = a + 1 := by
    rw [heq]
    exact hR
  rw [Nat.factorization_mul hA hB, Finsupp.add_apply, hsum] at h1
  exact h1
