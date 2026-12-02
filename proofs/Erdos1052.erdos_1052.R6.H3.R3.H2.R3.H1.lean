import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R3

-- Step Erdos1052.erdos_1052.R6.H3.R3.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R6.H3.R3.H2.R3
-- Credit: @DataCraftsmanAU
-- Write a = 4b. At a prime q dividing 1 + 2^a, x = 2^b has x^4 = -1, so x has order 8 and q = 1 mod 8.
-- Also 1 + 2^a = 2 mod 3, so some prime factor q = 2 mod 3 occurs to an odd power, and then q = 17 mod 24.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R3.H1 := by
  intro a ha h4
  obtain ⟨b, rfl⟩ := h4
  have hb : 0 < b := by omega
  have hN0 : 1 + 2 ^ (4 * b) ≠ 0 := by positivity
  have h8 : ∀ q ∈ (1 + 2 ^ (4 * b)).primeFactors, q % 8 = 1 := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    haveI := Fact.mk hqp
    have h0 : ((1 + 2 ^ (4 * b) : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hqd
    push_cast at h0
    have hx4 : ((2 : ZMod q) ^ b) ^ 4 = -1 := by
      rw [← pow_mul, mul_comm]
      linear_combination h0
    have hq2 : q ≠ 2 := by
      rintro rfl
      have h2 : 2 ∣ 2 ^ (4 * b) := dvd_pow_self 2 (by omega)
      have h1 : 2 ∣ 1 := by simpa using Nat.dvd_sub hqd h2
      omega
    haveI : Fact (2 < q) := ⟨by have := hqp.two_le; omega⟩
    have hne : ¬ ((2 : ZMod q) ^ b) ^ 2 ^ 2 = 1 := by
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num, hx4]
      exact ZMod.neg_one_ne_one
    have hfin : ((2 : ZMod q) ^ b) ^ 2 ^ (2 + 1) = 1 := by
      rw [show (2 : ℕ) ^ (2 + 1) = 4 * 2 by norm_num, pow_mul, hx4]
      norm_num
    have hord := orderOf_eq_prime_pow hne hfin
    have hx0 : (2 : ZMod q) ^ b ≠ 0 := by
      intro h
      rw [h] at hx4
      norm_num at hx4
    have hdvd := ZMod.orderOf_dvd_card_sub_one hx0
    rw [hord] at hdvd
    have := hqp.two_le
    norm_num at hdvd
    omega
  have h3 : ((1 + 2 ^ (4 * b) : ℕ) : ZMod 3) = 2 := by
    push_cast
    rw [pow_mul, show (2 : ZMod 3) ^ 4 = 1 by decide, one_pow]
    decide
  by_contra hcon
  push Not at hcon
  have hprod := Nat.prod_factorization_pow_eq_self hN0
  rw [Finsupp.prod, Nat.support_factorization] at hprod
  have h1 : ((∏ p ∈ (1 + 2 ^ (4 * b)).primeFactors,
      p ^ (1 + 2 ^ (4 * b)).factorization p : ℕ) : ZMod 3) = 1 := by
    push_cast
    apply Finset.prod_eq_one
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hq8 := h8 q hq
    have hmod : ((q : ℕ) : ZMod 3) = ((q % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod q 3).symm
    have hcase : q % 3 = 1 ∨ q % 3 = 2 := by
      have h3q : q ≠ 3 := by
        rintro rfl
        norm_num at hq8
      have : ¬ 3 ∣ q := fun h => h3q ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).1 h).symm
      omega
    rcases hcase with h | h
    · rw [hmod, h]
      simp
    · have he : Even ((1 + 2 ^ (4 * b)).factorization q) := by
        simpa using hcon q hq (by omega)
      obtain ⟨k, hk⟩ := he
      rw [hmod, h, hk, ← two_mul, pow_mul, show ((2 : ℕ) : ZMod 3) ^ 2 = 1 by decide, one_pow]
  rw [hprod, h3] at h1
  exact absurd h1 (by decide)
