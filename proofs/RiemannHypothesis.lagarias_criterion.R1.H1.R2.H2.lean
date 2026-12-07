import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2
import Mathlib

namespace RobinCAEngine

open Real Finset Filter
open scoped ArithmeticFunction.sigma

/- ## 1. Prime-Power Formula and Colossally Abundant Maximizer at `ε = 1/28` (`m = 55440`) -/

lemma sigma_prime_pow_val (p : ℕ) (hp : p.Prime) (a : ℕ) :
    σ 1 (p ^ a) = ∑ i ∈ range (a + 1), p ^ i := by
  simpa using ArithmeticFunction.sigma_one_apply_prime_pow hp (i := a)

lemma sigma_prime_pow_mul (p : ℕ) (hp : p.Prime) (a : ℕ) :
    σ 1 (p ^ a) * (p - 1) = p ^ (a + 1) - 1 := by
  rw [sigma_prime_pow_val p hp a]
  have h := geom_sum_mul_add (p - 1) (a + 1)
  have hp1 : 1 ≤ p := hp.one_le
  have h1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp1
  rw [h1] at h
  omega

lemma sigma_prime_pow_lt (p : ℕ) (hp : p.Prime) (a : ℕ) :
    σ 1 (p ^ a) * (p - 1) < p ^ (a + 1) := by
  have h := sigma_prime_pow_mul p hp a
  have hpos : 0 < p ^ (a + 1) := pow_pos hp.pos _
  omega

lemma sigma_prime_pow_div_lt (p : ℕ) (hp : p.Prime) (a : ℕ) :
    (σ 1 (p ^ a) : ℝ) / (p ^ a : ℝ) < (p : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hlt : ((σ 1 (p ^ a) * (p - 1) : ℕ) : ℝ) < ((p ^ (a + 1) : ℕ) : ℝ) := by
    exact_mod_cast sigma_prime_pow_lt p hp a
  rw [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one, Nat.cast_pow, pow_succ] at hlt
  rw [div_lt_div_iff₀ (by positivity) (by linarith)]
  nlinarith

def aStar (p : ℕ) : ℕ :=
  if p = 2 then 4
  else if p = 3 then 2
  else if p = 5 ∨ p = 7 ∨ p = 11 then 1
  else 0

lemma sigma_pow_exact (p : ℕ) (hp : p.Prime) (a : ℕ) :
    σ 1 (p ^ a) = (p ^ (a + 1) - 1) / (p - 1) := by
  have h := sigma_prime_pow_mul p hp a
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  rw [← h, Nat.mul_div_cancel _ hp1]

lemma ca28_prime_factor_lt (p : ℕ) (hp : p.Prime) (a : ℕ) (hne : a ≠ aStar p) :
    (σ 1 (p ^ a) * p ^ aStar p) ^ 28 * p ^ aStar p <
      (σ 1 (p ^ aStar p) * p ^ a) ^ 28 * p ^ a := by
  by_cases h2 : p = 2
  · subst h2
    simp only [aStar, ↓reduceIte] at hne ⊢
    by_cases ha : a < 6
    · rw [sigma_pow_exact 2 (by decide) a, sigma_pow_exact 2 (by decide) 4]
      interval_cases a <;> (try contradiction) <;> decide
    · have ha6 : 6 ≤ a := by omega
      have hsig : σ 1 (2 ^ a) < 2 ^ (a + 1) := by
        simpa using sigma_prime_pow_lt 2 (by decide) a
      have hpow : (σ 1 (2 ^ a) * 2 ^ 4) ^ 28 * 2 ^ 4 < (2 ^ (a + 1) * 2 ^ 4) ^ 28 * 2 ^ 4 := by
        have h1 : σ 1 (2 ^ a) * 2 ^ 4 < 2 ^ (a + 1) * 2 ^ 4 := Nat.mul_lt_mul_of_pos_right hsig (by positivity)
        exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h1 (by decide)) (by positivity)
      have h16 : σ 1 (2 ^ 4) = 31 := by rw [sigma_pow_exact 2 (by decide) 4]; decide
      rw [h16]
      have htail : (2 * 2 ^ 4) ^ 28 * 2 ^ 4 ≤ 31 ^ 28 * 2 ^ 6 := by decide
      have h2a : 2 ^ 6 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha6
      calc (σ 1 (2 ^ a) * 2 ^ 4) ^ 28 * 2 ^ 4
          < (2 ^ (a + 1) * 2 ^ 4) ^ 28 * 2 ^ 4 := hpow
        _ = (2 * 2 ^ 4) ^ 28 * 2 ^ 4 * (2 ^ a) ^ 28 := by rw [pow_succ]; ring
        _ ≤ 31 ^ 28 * 2 ^ 6 * (2 ^ a) ^ 28 := Nat.mul_le_mul_right _ htail
        _ ≤ 31 ^ 28 * 2 ^ a * (2 ^ a) ^ 28 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2a)
        _ = (31 * 2 ^ a) ^ 28 * 2 ^ a := by ring
  · by_cases h3 : p = 3
    · subst h3
      simp only [aStar, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hne ⊢
      by_cases ha : a < 3
      · rw [sigma_pow_exact 3 (by decide) a, sigma_pow_exact 3 (by decide) 2]
        interval_cases a <;> (try contradiction) <;> decide
      · have ha3 : 3 ≤ a := by omega
        have hsig : σ 1 (3 ^ a) * 2 < 3 ^ (a + 1) := sigma_prime_pow_lt 3 (by decide) a
        have h9 : σ 1 (3 ^ 2) = 13 := by rw [sigma_pow_exact 3 (by decide) 2]; decide
        rw [h9]
        have htail : (3 * 3 ^ 2) ^ 28 * 3 ^ 2 ≤ (2 * 13) ^ 28 * 3 ^ 3 := by decide
        have h3a : 3 ^ 3 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha3
        have hmul : 2 ^ 28 * ((σ 1 (3 ^ a) * 3 ^ 2) ^ 28 * 3 ^ 2) <
            2 ^ 28 * ((13 * 3 ^ a) ^ 28 * 3 ^ a) := by
          have h1 : (σ 1 (3 ^ a) * 2 * 3 ^ 2) ^ 28 * 3 ^ 2 < (3 ^ (a + 1) * 3 ^ 2) ^ 28 * 3 ^ 2 := by
            have h0 : σ 1 (3 ^ a) * 2 * 3 ^ 2 < 3 ^ (a + 1) * 3 ^ 2 := Nat.mul_lt_mul_of_pos_right hsig (by positivity)
            exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h0 (by decide)) (by positivity)
          calc 2 ^ 28 * ((σ 1 (3 ^ a) * 3 ^ 2) ^ 28 * 3 ^ 2)
              = (σ 1 (3 ^ a) * 2 * 3 ^ 2) ^ 28 * 3 ^ 2 := by ring
            _ < (3 ^ (a + 1) * 3 ^ 2) ^ 28 * 3 ^ 2 := h1
            _ = (3 * 3 ^ 2) ^ 28 * 3 ^ 2 * (3 ^ a) ^ 28 := by rw [pow_succ]; ring
            _ ≤ (2 * 13) ^ 28 * 3 ^ 3 * (3 ^ a) ^ 28 := Nat.mul_le_mul_right _ htail
            _ ≤ (2 * 13) ^ 28 * 3 ^ a * (3 ^ a) ^ 28 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3a)
            _ = 2 ^ 28 * ((13 * 3 ^ a) ^ 28 * 3 ^ a) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
    · by_cases h5 : p = 5
      · subst h5
        simp only [aStar, show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, true_or, ↓reduceIte] at hne ⊢
        by_cases ha : a = 0
        · subst ha; rw [sigma_pow_exact 5 (by decide) 0, sigma_pow_exact 5 (by decide) 1]; decide
        · have ha2 : 2 ≤ a := by omega
          have hsig : σ 1 (5 ^ a) * 4 < 5 ^ (a + 1) := sigma_prime_pow_lt 5 (by decide) a
          have h51 : σ 1 (5 ^ 1) = 6 := by rw [sigma_pow_exact 5 (by decide) 1]; decide
          rw [h51]
          have htail : (5 * 5 ^ 1) ^ 28 * 5 ^ 1 ≤ (4 * 6) ^ 28 * 5 ^ 2 := by decide
          have h5a : 5 ^ 2 ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha2
          have hmul : 4 ^ 28 * ((σ 1 (5 ^ a) * 5 ^ 1) ^ 28 * 5 ^ 1) <
              4 ^ 28 * ((6 * 5 ^ a) ^ 28 * 5 ^ a) := by
            have h1 : (σ 1 (5 ^ a) * 4 * 5 ^ 1) ^ 28 * 5 ^ 1 < (5 ^ (a + 1) * 5 ^ 1) ^ 28 * 5 ^ 1 := by
              have h0 : σ 1 (5 ^ a) * 4 * 5 ^ 1 < 5 ^ (a + 1) * 5 ^ 1 := Nat.mul_lt_mul_of_pos_right hsig (by positivity)
              exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h0 (by decide)) (by positivity)
            calc 4 ^ 28 * ((σ 1 (5 ^ a) * 5 ^ 1) ^ 28 * 5 ^ 1)
                = (σ 1 (5 ^ a) * 4 * 5 ^ 1) ^ 28 * 5 ^ 1 := by ring
              _ < (5 ^ (a + 1) * 5 ^ 1) ^ 28 * 5 ^ 1 := h1
              _ = (5 * 5 ^ 1) ^ 28 * 5 ^ 1 * (5 ^ a) ^ 28 := by rw [pow_succ]; ring
              _ ≤ (4 * 6) ^ 28 * 5 ^ 2 * (5 ^ a) ^ 28 := Nat.mul_le_mul_right _ htail
              _ ≤ (4 * 6) ^ 28 * 5 ^ a * (5 ^ a) ^ 28 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h5a)
              _ = 4 ^ 28 * ((6 * 5 ^ a) ^ 28 * 5 ^ a) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
      · by_cases h7 : p = 7
        · subst h7
          simp only [aStar, show (7 : ℕ) ≠ 2 by decide, show (7 : ℕ) ≠ 3 by decide,
            show (7 : ℕ) ≠ 5 by decide, true_or, false_or, ↓reduceIte] at hne ⊢
          by_cases ha : a = 0
          · subst ha; rw [sigma_pow_exact 7 (by decide) 0, sigma_pow_exact 7 (by decide) 1]; decide
          · have ha2 : 2 ≤ a := by omega
            have hsig : σ 1 (7 ^ a) * 6 < 7 ^ (a + 1) := sigma_prime_pow_lt 7 (by decide) a
            have h71 : σ 1 (7 ^ 1) = 8 := by rw [sigma_pow_exact 7 (by decide) 1]; decide
            rw [h71]
            have htail : (7 * 7 ^ 1) ^ 28 * 7 ^ 1 ≤ (6 * 8) ^ 28 * 7 ^ 2 := by decide
            have h7a : 7 ^ 2 ≤ 7 ^ a := Nat.pow_le_pow_right (by decide) ha2
            have hmul : 6 ^ 28 * ((σ 1 (7 ^ a) * 7 ^ 1) ^ 28 * 7 ^ 1) <
                6 ^ 28 * ((8 * 7 ^ a) ^ 28 * 7 ^ a) := by
              have h1 : (σ 1 (7 ^ a) * 6 * 7 ^ 1) ^ 28 * 7 ^ 1 < (7 ^ (a + 1) * 7 ^ 1) ^ 28 * 7 ^ 1 := by
                have h0 : σ 1 (7 ^ a) * 6 * 7 ^ 1 < 7 ^ (a + 1) * 7 ^ 1 := Nat.mul_lt_mul_of_pos_right hsig (by positivity)
                exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h0 (by decide)) (by positivity)
              calc 6 ^ 28 * ((σ 1 (7 ^ a) * 7 ^ 1) ^ 28 * 7 ^ 1)
                  = (σ 1 (7 ^ a) * 6 * 7 ^ 1) ^ 28 * 7 ^ 1 := by ring
                _ < (7 ^ (a + 1) * 7 ^ 1) ^ 28 * 7 ^ 1 := h1
                _ = (7 * 7 ^ 1) ^ 28 * 7 ^ 1 * (7 ^ a) ^ 28 := by rw [pow_succ]; ring
                _ ≤ (6 * 8) ^ 28 * 7 ^ 2 * (7 ^ a) ^ 28 := Nat.mul_le_mul_right _ htail
                _ ≤ (6 * 8) ^ 28 * 7 ^ a * (7 ^ a) ^ 28 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h7a)
                _ = 6 ^ 28 * ((8 * 7 ^ a) ^ 28 * 7 ^ a) := by ring
            exact Nat.lt_of_mul_lt_mul_left hmul
        · by_cases h11 : p = 11
          · subst h11
            simp only [aStar, show (11 : ℕ) ≠ 2 by decide, show (11 : ℕ) ≠ 3 by decide,
              show (11 : ℕ) ≠ 5 by decide, show (11 : ℕ) ≠ 7 by decide, or_true, ↓reduceIte] at hne ⊢
            by_cases ha : a = 0
            · subst ha; rw [sigma_pow_exact 11 (by decide) 0, sigma_pow_exact 11 (by decide) 1]; decide
            · have ha2 : 2 ≤ a := by omega
              have hsig : σ 1 (11 ^ a) * 10 < 11 ^ (a + 1) := sigma_prime_pow_lt 11 (by decide) a
              have h111 : σ 1 (11 ^ 1) = 12 := by rw [sigma_pow_exact 11 (by decide) 1]; decide
              rw [h111]
              have htail : (11 * 11 ^ 1) ^ 28 * 11 ^ 1 ≤ (10 * 12) ^ 28 * 11 ^ 2 := by decide
              have h11a : 11 ^ 2 ≤ 11 ^ a := Nat.pow_le_pow_right (by decide) ha2
              have hmul : 10 ^ 28 * ((σ 1 (11 ^ a) * 11 ^ 1) ^ 28 * 11 ^ 1) <
                  10 ^ 28 * ((12 * 11 ^ a) ^ 28 * 11 ^ a) := by
                have h1 : (σ 1 (11 ^ a) * 10 * 11 ^ 1) ^ 28 * 11 ^ 1 < (11 ^ (a + 1) * 11 ^ 1) ^ 28 * 11 ^ 1 := by
                  have h0 : σ 1 (11 ^ a) * 10 * 11 ^ 1 < 11 ^ (a + 1) * 11 ^ 1 := Nat.mul_lt_mul_of_pos_right hsig (by positivity)
                  exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h0 (by decide)) (by positivity)
                calc 10 ^ 28 * ((σ 1 (11 ^ a) * 11 ^ 1) ^ 28 * 11 ^ 1)
                    = (σ 1 (11 ^ a) * 10 * 11 ^ 1) ^ 28 * 11 ^ 1 := by ring
                  _ < (11 ^ (a + 1) * 11 ^ 1) ^ 28 * 11 ^ 1 := h1
                  _ = (11 * 11 ^ 1) ^ 28 * 11 ^ 1 * (11 ^ a) ^ 28 := by rw [pow_succ]; ring
                  _ ≤ (10 * 12) ^ 28 * 11 ^ 2 * (11 ^ a) ^ 28 := Nat.mul_le_mul_right _ htail
                  _ ≤ (10 * 12) ^ 28 * 11 ^ a * (11 ^ a) ^ 28 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h11a)
                  _ = 10 ^ 28 * ((12 * 11 ^ a) ^ 28 * 11 ^ a) := by ring
              exact Nat.lt_of_mul_lt_mul_left hmul
          · have hp13 : 13 ≤ p := by
              have hp2 := hp.two_le
              by_contra hlt
              push Not at hlt
              interval_cases p <;> (try contradiction) <;> exact absurd hp (by decide)
            have haStar0 : aStar p = 0 := by simp [aStar, h2, h3, h5, h7, h11]
            rw [haStar0] at hne ⊢
            have ha1 : 1 ≤ a := by omega
            have hsig1 : σ 1 1 = 1 := by simp
            simp only [pow_zero, mul_one, hsig1, one_mul]
            have hsig : σ 1 (p ^ a) * (p - 1) < p ^ (a + 1) := sigma_prime_pow_lt p hp a
            have hratio : p ^ 28 ≤ (p - 1) ^ 28 * p := by
              have hle : p * 12 ≤ (p - 1) * 13 := by omega
              have h13 : 13 ^ 28 ≤ 12 ^ 28 * 13 := by decide
              have hmul1 : 12 ^ 28 * p ^ 28 ≤ 12 ^ 28 * ((p - 1) ^ 28 * p) := by
                calc 12 ^ 28 * p ^ 28
                    = (p * 12) ^ 28 := by ring
                  _ ≤ ((p - 1) * 13) ^ 28 := Nat.pow_le_pow_left hle 28
                  _ = (p - 1) ^ 28 * 13 ^ 28 := by ring
                  _ ≤ (p - 1) ^ 28 * (12 ^ 28 * 13) := Nat.mul_le_mul_left _ h13
                  _ ≤ (p - 1) ^ 28 * (12 ^ 28 * p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp13)
                  _ = 12 ^ 28 * ((p - 1) ^ 28 * p) := by ring
              exact Nat.le_of_mul_le_mul_left hmul1 (by positivity)
            have hpa : p ≤ p ^ a := by simpa using Nat.pow_le_pow_right hp.pos ha1
            have hmul : (p - 1) ^ 28 * (σ 1 (p ^ a)) ^ 28 < (p - 1) ^ 28 * ((p ^ a) ^ 28 * p ^ a) := by
              calc (p - 1) ^ 28 * (σ 1 (p ^ a)) ^ 28
                  = (σ 1 (p ^ a) * (p - 1)) ^ 28 := by ring
                _ < (p ^ (a + 1)) ^ 28 := Nat.pow_lt_pow_left hsig (by decide)
                _ = p ^ 28 * (p ^ a) ^ 28 := by rw [pow_succ]; ring
                _ ≤ (p - 1) ^ 28 * p * (p ^ a) ^ 28 := Nat.mul_le_mul_right _ hratio
                _ ≤ (p - 1) ^ 28 * p ^ a * (p ^ a) ^ 28 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpa)
                _ = (p - 1) ^ 28 * ((p ^ a) ^ 28 * p ^ a) := by ring
            exact Nat.lt_of_mul_lt_mul_left hmul

lemma ca28_prime_factor_le (p : ℕ) (hp : p.Prime) (a : ℕ) :
    (σ 1 (p ^ a) * p ^ aStar p) ^ 28 * p ^ aStar p ≤
      (σ 1 (p ^ aStar p) * p ^ a) ^ 28 * p ^ a := by
  by_cases h : a = aStar p
  · subst h; exact le_rfl
  · exact (ca28_prime_factor_lt p hp a h).le

lemma sigma_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    σ 1 n = ∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p) := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors hn]
  apply Finset.prod_congr rfl
  intro p hp
  rw [sigma_prime_pow_val p (Nat.prime_of_mem_primeFactors hp)]

lemma prod_primeFactors_extend {S : Finset ℕ} {n : ℕ} (hn : n ≠ 0) (hsub : n.primeFactors ⊆ S) :
    ∏ p ∈ S, p ^ n.factorization p = n := by
  rw [← Finset.prod_subset hsub]
  · exact (Nat.prod_primeFactors_pow_factorization hn).symm
  · intro p _ hp
    have h0 : n.factorization p = 0 := by
      by_contra hne
      have hmem : p ∈ n.primeFactors := by rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact hp hmem
    simp [h0]

lemma sigma_eq_prod_extend {S : Finset ℕ} {n : ℕ} (hn : n ≠ 0) (hsub : n.primeFactors ⊆ S) :
    σ 1 n = ∏ p ∈ S, σ 1 (p ^ n.factorization p) := by
  rw [← Finset.prod_subset hsub]
  · exact sigma_eq_prod_primeFactors hn
  · intro p _ hp
    have h0 : n.factorization p = 0 := by
      by_contra hne
      have hmem : p ∈ n.primeFactors := by rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact hp hmem
    simp [h0]

lemma fac_55440 (p : ℕ) : (55440 : ℕ).factorization p = aStar p := by
  have h55440 : (55440 : ℕ) = 2 ^ 4 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 := by norm_num
  rw [h55440]
  have h2 : Nat.Prime 2 := by decide
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have h7 : Nat.Prime 7 := by decide
  have h11 : Nat.Prime 11 := by decide
  repeat rw [Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Nat.factorization_pow, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, h2.factorization, h3.factorization, h5.factorization, h7.factorization,
    h11.factorization, Finsupp.single_apply, aStar]
  split_ifs <;> omega

lemma primeFactors_55440 : (55440 : ℕ).primeFactors = {2, 3, 5, 7, 11} := by
  ext p
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, fac_55440]
  simp only [aStar, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all

theorem ca28_global (n : ℕ) (hn : n ≠ 0) :
    (σ 1 n * 55440) ^ 28 * 55440 ≤ (σ 1 55440 * n) ^ 28 * n := by
  let S := n.primeFactors ∪ {2, 3, 5, 7, 11}
  have hn_sub : n.primeFactors ⊆ S := Finset.subset_union_left
  have hm_sub : (55440 : ℕ).primeFactors ⊆ S := by rw [primeFactors_55440]; exact Finset.subset_union_right
  have hS_prime : ∀ p ∈ S, p.Prime := by
    intro p hp
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | rfl | rfl | rfl | rfl | rfl
    · exact Nat.prime_of_mem_primeFactors hp
    · decide
    · decide
    · decide
    · decide
    · decide
  have hprod : ∏ p ∈ S, ((σ 1 (p ^ n.factorization p) * p ^ aStar p) ^ 28 * p ^ aStar p) ≤
      ∏ p ∈ S, ((σ 1 (p ^ aStar p) * p ^ n.factorization p) ^ 28 * p ^ n.factorization p) :=
    Finset.prod_le_prod' fun p hp => ca28_prime_factor_le p (hS_prime p hp) (n.factorization p)
  have hLHS : ∏ p ∈ S, ((σ 1 (p ^ n.factorization p) * p ^ aStar p) ^ 28 * p ^ aStar p) =
      (σ 1 n * 55440) ^ 28 * 55440 := by
    simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow]
    have h1 := sigma_eq_prod_extend hn hn_sub
    have h2 : ∏ p ∈ S, p ^ aStar p = 55440 := by
      simpa [fac_55440] using prod_primeFactors_extend (by decide : (55440 : ℕ) ≠ 0) hm_sub
    rw [← h1, h2]
  have hRHS : ∏ p ∈ S, ((σ 1 (p ^ aStar p) * p ^ n.factorization p) ^ 28 * p ^ n.factorization p) =
      (σ 1 55440 * n) ^ 28 * n := by
    simp only [Finset.prod_mul_distrib, Finset.prod_pow]
    have h1 : ∏ p ∈ S, σ 1 (p ^ aStar p) = σ 1 55440 := by
      simpa [fac_55440] using (sigma_eq_prod_extend (by decide : (55440 : ℕ) ≠ 0) hm_sub).symm
    have h2 := prod_primeFactors_extend hn hn_sub
    rw [h1, h2]
  rwa [hLHS, hRHS] at hprod

theorem ca28_strict (n : ℕ) (hn : n ≠ 0) (hne : n ≠ 55440) :
    (σ 1 n * 55440) ^ 28 * 55440 < (σ 1 55440 * n) ^ 28 * n := by
  let S := n.primeFactors ∪ {2, 3, 5, 7, 11}
  have hn_sub : n.primeFactors ⊆ S := Finset.subset_union_left
  have hm_sub : (55440 : ℕ).primeFactors ⊆ S := by rw [primeFactors_55440]; exact Finset.subset_union_right
  have hS_prime : ∀ p ∈ S, p.Prime := by
    intro p hp
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | rfl | rfl | rfl | rfl | rfl
    · exact Nat.prime_of_mem_primeFactors hp
    · decide
    · decide
    · decide
    · decide
    · decide
  have hex : ∃ p ∈ S, n.factorization p ≠ aStar p := by
    by_contra hall
    push_neg at hall
    have heq : n = 55440 := by
      rw [← prod_primeFactors_extend hn hn_sub, ← prod_primeFactors_extend (by decide : (55440 : ℕ) ≠ 0) hm_sub]
      apply Finset.prod_congr rfl
      intro p hp
      rw [hall p hp, fac_55440]
    exact hne heq
  obtain ⟨p0, hp0, hne0⟩ := hex
  have hprod : ∏ p ∈ S, ((σ 1 (p ^ n.factorization p) * p ^ aStar p) ^ 28 * p ^ aStar p) <
      ∏ p ∈ S, ((σ 1 (p ^ aStar p) * p ^ n.factorization p) ^ 28 * p ^ n.factorization p) := by
    rw [← Finset.mul_prod_erase _ _ hp0, ← Finset.mul_prod_erase _ _ hp0]
    apply Nat.mul_lt_mul_of_lt_of_le
    · exact ca28_prime_factor_lt p0 (hS_prime p0 hp0) (n.factorization p0) hne0
    · exact Finset.prod_le_prod' fun p hp => ca28_prime_factor_le p (hS_prime p (Finset.mem_of_mem_erase hp)) (n.factorization p)
    · apply Finset.prod_pos
      intro p hp
      have hp' := hS_prime p (Finset.mem_of_mem_erase hp)
      have hsig_pos : 0 < σ 1 (p ^ aStar p) := by
        rw [sigma_prime_pow_val p hp']
        exact Finset.sum_pos (fun _ _ => pow_pos hp'.pos _) ⟨0, by simp⟩
      exact Nat.mul_pos (pow_pos (Nat.mul_pos hsig_pos (pow_pos hp'.pos _)) _) (pow_pos hp'.pos _)
  have hLHS : ∏ p ∈ S, ((σ 1 (p ^ n.factorization p) * p ^ aStar p) ^ 28 * p ^ aStar p) =
      (σ 1 n * 55440) ^ 28 * 55440 := by
    simp only [Finset.prod_mul_distrib, Finset.prod_pow]
    have h1 := sigma_eq_prod_extend hn hn_sub
    have h2 : ∏ p ∈ S, p ^ aStar p = 55440 := by
      simpa [fac_55440] using prod_primeFactors_extend (by decide : (55440 : ℕ) ≠ 0) hm_sub
    rw [← h1, h2]
  have hRHS : ∏ p ∈ S, ((σ 1 (p ^ aStar p) * p ^ n.factorization p) ^ 28 * p ^ n.factorization p) =
      (σ 1 55440 * n) ^ 28 * n := by
    simp only [Finset.prod_mul_distrib, Finset.prod_pow]
    have h1 : ∏ p ∈ S, σ 1 (p ^ aStar p) = σ 1 55440 := by
      simpa [fac_55440] using (sigma_eq_prod_extend (by decide : (55440 : ℕ) ≠ 0) hm_sub).symm
    have h2 := prod_primeFactors_extend hn hn_sub
    rw [h1, h2]
  rwa [hLHS, hRHS] at hprod

lemma sigma_55440 : σ 1 55440 = 232128 := by
  have h := sigma_eq_prod_extend (S := {2, 3, 5, 7, 11}) (by decide : (55440 : ℕ) ≠ 0)
    (by rw [primeFactors_55440])
  rw [h]
  simp only [fac_55440, aStar, Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 5, 7, 11} : Finset ℕ)),
    Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5, 7, 11} : Finset ℕ)),
    Finset.prod_insert (by decide : (5 : ℕ) ∉ ({7, 11} : Finset ℕ)),
    Finset.prod_insert (by decide : (7 : ℕ) ∉ ({11} : Finset ℕ)),
    Finset.prod_singleton]
  simp only [show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 5 by decide, show (2 : ℕ) ≠ 7 by decide,
    show (2 : ℕ) ≠ 11 by decide, show (3 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 2 by decide,
    show (5 : ℕ) ≠ 3 by decide, show (7 : ℕ) ≠ 2 by decide, show (7 : ℕ) ≠ 3 by decide,
    show (7 : ℕ) ≠ 5 by decide, show (11 : ℕ) ≠ 2 by decide, show (11 : ℕ) ≠ 3 by decide,
    show (11 : ℕ) ≠ 5 by decide, show (11 : ℕ) ≠ 7 by decide, ↓reduceIte, true_or, false_or, or_true]
  rw [sigma_pow_exact 2 (by decide), sigma_pow_exact 3 (by decide),
    sigma_pow_exact 5 (by decide), sigma_pow_exact 7 (by decide),
    sigma_pow_exact 11 (by decide)]
  decide

/- ## 2. Tight Lower Bound `17808 / 10000 < exp eulerMascheroniConstant` -/

end RobinCAEngine

theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2.H2 :=
  fun n hn hle => RobinCAEngine.ca28_strict n hn (by omega)
