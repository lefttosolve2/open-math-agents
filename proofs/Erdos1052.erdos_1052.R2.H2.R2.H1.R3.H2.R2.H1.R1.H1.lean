import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R2.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R2.H1.R1
-- Credit: @josusanmartin
-- Comparing the 2-adic valuations of both sides: the right side is 2 ^ (a + 1) times an odd number.

lemma oma_ne_two {a c : ℕ} (ha : 1 ≤ a) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) :
    ∀ p ∈ S, p ≠ 2 := by
  intro p hp h2
  obtain ⟨_, hnd⟩ := hS p hp
  rw [h2] at hnd
  exact hnd (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c)

lemma oma_two_dvd {a c : ℕ} (ha : 1 ≤ a) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) :
    ∀ p ∈ S, 2 ∣ 1 + p := by
  intro p hp
  obtain ⟨k, hk⟩ := (hS p hp).1.odd_of_ne_two (oma_ne_two ha hS p hp)
  exact ⟨k + 1, by omega⟩

lemma oma_cop {a c : ℕ} (hc : Odd c) (ha : 1 ≤ a) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) : Nat.Coprime 2 (c * ∏ p ∈ S, p) := by
  apply Nat.Coprime.mul_right
  · refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_
    intro h
    obtain ⟨k, hk⟩ := hc
    obtain ⟨m, hm⟩ := h
    omega
  · apply Nat.Coprime.prod_right
    intro p hp
    exact (Nat.coprime_primes Nat.prime_two (hS p hp).1).mpr (Ne.symm (oma_ne_two ha hS p hp))

lemma oma_pow_bound {a c m : ℕ} (hc : Odd c) (ha : 1 ≤ a) {S : Finset ℕ} {Q : ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (heq : Q * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hm : 2 ^ m ∣ ∏ p ∈ S, (1 + p)) : m ≤ a + 1 := by
  have hdiv2 : 2 ^ m ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have hring : 2 ^ (a + 1) * (c * ∏ p ∈ S, p) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by ring
    rw [hring, ← heq]
    exact Dvd.dvd.mul_left hm _
  have h3 : 2 ^ m ∣ 2 ^ (a + 1) := (Nat.Coprime.pow_left m (oma_cop hc ha hS)).dvd_of_dvd_mul_right hdiv2
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h3

lemma oma_card_le (c a : ℕ) (S : Finset ℕ) (hc : Odd c) (ha : 1 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) {Q : ℕ}
    (heq : Q * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) : S.card ≤ a + 1 := by
  apply oma_pow_bound hc ha hS heq
  rw [← Finset.prod_const]
  exact Finset.prod_dvd_prod_of_dvd _ _ (oma_two_dvd ha hS)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2_H1_R1.H1 := by
  intro c a S hc ha hS heq
  have hQ : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q _ => by omega)
  have hP : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hcop := oma_cop hc ha hS
  have hm0 : c * ∏ p ∈ S, p ≠ 0 := by
    intro h0
    rw [h0] at hcop
    simp at hcop
  have hR : ((2 * (2 ^ a * c)) * ∏ p ∈ S, p).factorization 2 = a + 1 := by
    have e : (2 * (2 ^ a * c)) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by ring
    rw [e, Nat.factorization_mul (by positivity) hm0, Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop)]
    simp
  have hL := congrArg (fun m : ℕ => m.factorization 2) heq
  have hPf : (∏ p ∈ S, (1 + p)).factorization 2 = ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finset_sum_apply]
  rw [hR, Nat.factorization_mul hQ hP, Finsupp.add_apply, hPf] at hL
  exact hL
