import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R3
-- Credit: @sn31122
-- H1 := ∀ c : ℕ, Odd c → ∀ a : ℕ, ∀ S : Finset ℕ,     let b := 2 ^ a * c     let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)     5 ≤ a → S ⊆ Finset.Icc 3 u →     (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →     u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →     (∑ t ∈ S, (1 + t).factorization 2) ≤ a + 1 ∧ S.card ≤ a + 1

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R3.H1 := by
  intro c hc a S b u ha _ hS hbal
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have h2a0 : 2 ^ a ≠ 0 := by positivity
  have hb0 : b ≠ 0 := mul_ne_zero h2a0 hc0
  have hprod_ne : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have h2_not_dvd_prod : ¬ 2 ∣ ∏ p ∈ S, p := by
    intro hd
    obtain ⟨p, hp, h2p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hd
    have hp2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hp).1).mp h2p
    subst hp2
    exact (hS 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  have h2_not_dvd_c : ¬ 2 ∣ c := by
    obtain ⟨k, rfl⟩ := hc
    omega
  have hpow_dvd : 2 ^ (∑ t ∈ S, (1 + t).factorization 2) ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun t _ => Nat.ordProj_dvd (1 + t) 2
  have hdvd : 2 ^ (∑ t ∈ S, (1 + t).factorization 2) ∣ (2 * b) * ∏ p ∈ S, p :=
    hpow_dvd.trans ((dvd_mul_left _ u).trans (by rw [hbal]))
  have hle : (∑ t ∈ S, (1 + t).factorization 2) ≤ ((2 * b) * ∏ p ∈ S, p).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero (mul_ne_zero (by norm_num) hb0) hprod_ne)).mp hdvd
  have hfac : ((2 * b) * ∏ p ∈ S, p).factorization 2 = a + 1 := by
    rw [Nat.factorization_mul (mul_ne_zero (by norm_num) hb0) hprod_ne, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h2_not_dvd_prod, add_zero,
      Nat.factorization_mul (by norm_num) hb0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]
    dsimp only [b]
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2_not_dvd_c, add_zero]
    omega
  have hsum : (∑ t ∈ S, (1 + t).factorization 2) ≤ a + 1 := hfac ▸ hle
  refine ⟨hsum, le_trans ?_ hsum⟩
  have h1 : S.card = ∑ _t ∈ S, 1 := by simp
  rw [h1]
  refine Finset.sum_le_sum fun t ht => ?_
  have ht2 : t ≠ 2 := by
    rintro rfl
    exact (hS 2 ht).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  have h2dvd : 2 ∣ 1 + t :=
    even_iff_two_dvd.mp (by simpa using Odd.add_odd odd_one ((hS t ht).1.odd_of_ne_two ht2))
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2dvd

