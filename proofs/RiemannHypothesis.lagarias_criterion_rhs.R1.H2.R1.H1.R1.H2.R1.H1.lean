import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Formal Proof of `RiemannHypothesis.lagarias_criterion_rhs.R1.H2.R1.H1.R1.H2.R1.H1`
-/

open scoped ArithmeticFunction.sigma

lemma robin_shell_n16 : (σ 1 16 * 55440) ^ 28 * 55440 < (232128 * 16) ^ 28 * 16 := by
  have hs : σ 1 16 = 31 := by
    have hs_0 : σ 1 (2 ^ 4) = 31 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 16 = 31 := by simpa using hs_0
    have hacc_0 : σ 1 16 = 31 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n17 : (σ 1 17 * 55440) ^ 28 * 55440 < (232128 * 17) ^ 28 * 17 := by
  have hs : σ 1 17 = 18 := by
    have hs_0 : σ 1 (17 ^ 1) = 18 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 17)]
      norm_num
    have hq_0 : σ 1 17 = 18 := by simpa using hs_0
    have hacc_0 : σ 1 17 = 18 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n18 : (σ 1 18 * 55440) ^ 28 * 55440 < (232128 * 18) ^ 28 * 18 := by
  have hs : σ 1 18 = 39 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (3 ^ 2) = 13 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_1 : σ 1 9 = 13 := by simpa using hs_1
    have hacc_1 : σ 1 18 = 39 := by
      rw [show (18 : ℕ) = 2 * 9 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n19 : (σ 1 19 * 55440) ^ 28 * 55440 < (232128 * 19) ^ 28 * 19 := by
  have hs : σ 1 19 = 20 := by
    have hs_0 : σ 1 (19 ^ 1) = 20 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 19)]
      norm_num
    have hq_0 : σ 1 19 = 20 := by simpa using hs_0
    have hacc_0 : σ 1 19 = 20 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n20 : (σ 1 20 * 55440) ^ 28 * 55440 < (232128 * 20) ^ 28 * 20 := by
  have hs : σ 1 20 = 42 := by
    have hs_0 : σ 1 (2 ^ 2) = 7 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 4 = 7 := by simpa using hs_0
    have hacc_0 : σ 1 4 = 7 := hq_0
    have hs_1 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_1 : σ 1 5 = 6 := by simpa using hs_1
    have hacc_1 : σ 1 20 = 42 := by
      rw [show (20 : ℕ) = 4 * 5 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n21 : (σ 1 21 * 55440) ^ 28 * 55440 < (232128 * 21) ^ 28 * 21 := by
  have hs : σ 1 21 = 32 := by
    have hs_0 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 3 = 4 := by simpa using hs_0
    have hacc_0 : σ 1 3 = 4 := hq_0
    have hs_1 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_1 : σ 1 7 = 8 := by simpa using hs_1
    have hacc_1 : σ 1 21 = 32 := by
      rw [show (21 : ℕ) = 3 * 7 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n22 : (σ 1 22 * 55440) ^ 28 * 55440 < (232128 * 22) ^ 28 * 22 := by
  have hs : σ 1 22 = 36 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (11 ^ 1) = 12 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 11)]
      norm_num
    have hq_1 : σ 1 11 = 12 := by simpa using hs_1
    have hacc_1 : σ 1 22 = 36 := by
      rw [show (22 : ℕ) = 2 * 11 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n23 : (σ 1 23 * 55440) ^ 28 * 55440 < (232128 * 23) ^ 28 * 23 := by
  have hs : σ 1 23 = 24 := by
    have hs_0 : σ 1 (23 ^ 1) = 24 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 23)]
      norm_num
    have hq_0 : σ 1 23 = 24 := by simpa using hs_0
    have hacc_0 : σ 1 23 = 24 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n24 : (σ 1 24 * 55440) ^ 28 * 55440 < (232128 * 24) ^ 28 * 24 := by
  have hs : σ 1 24 = 60 := by
    have hs_0 : σ 1 (2 ^ 3) = 15 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 8 = 15 := by simpa using hs_0
    have hacc_0 : σ 1 8 = 15 := hq_0
    have hs_1 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_1 : σ 1 3 = 4 := by simpa using hs_1
    have hacc_1 : σ 1 24 = 60 := by
      rw [show (24 : ℕ) = 8 * 3 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n25 : (σ 1 25 * 55440) ^ 28 * 55440 < (232128 * 25) ^ 28 * 25 := by
  have hs : σ 1 25 = 31 := by
    have hs_0 : σ 1 (5 ^ 2) = 31 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_0 : σ 1 25 = 31 := by simpa using hs_0
    have hacc_0 : σ 1 25 = 31 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n26 : (σ 1 26 * 55440) ^ 28 * 55440 < (232128 * 26) ^ 28 * 26 := by
  have hs : σ 1 26 = 42 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (13 ^ 1) = 14 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 13)]
      norm_num
    have hq_1 : σ 1 13 = 14 := by simpa using hs_1
    have hacc_1 : σ 1 26 = 42 := by
      rw [show (26 : ℕ) = 2 * 13 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n27 : (σ 1 27 * 55440) ^ 28 * 55440 < (232128 * 27) ^ 28 * 27 := by
  have hs : σ 1 27 = 40 := by
    have hs_0 : σ 1 (3 ^ 3) = 40 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 27 = 40 := by simpa using hs_0
    have hacc_0 : σ 1 27 = 40 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n28 : (σ 1 28 * 55440) ^ 28 * 55440 < (232128 * 28) ^ 28 * 28 := by
  have hs : σ 1 28 = 56 := by
    have hs_0 : σ 1 (2 ^ 2) = 7 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 4 = 7 := by simpa using hs_0
    have hacc_0 : σ 1 4 = 7 := hq_0
    have hs_1 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_1 : σ 1 7 = 8 := by simpa using hs_1
    have hacc_1 : σ 1 28 = 56 := by
      rw [show (28 : ℕ) = 4 * 7 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n29 : (σ 1 29 * 55440) ^ 28 * 55440 < (232128 * 29) ^ 28 * 29 := by
  have hs : σ 1 29 = 30 := by
    have hs_0 : σ 1 (29 ^ 1) = 30 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 29)]
      norm_num
    have hq_0 : σ 1 29 = 30 := by simpa using hs_0
    have hacc_0 : σ 1 29 = 30 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n30 : (σ 1 30 * 55440) ^ 28 * 55440 < (232128 * 30) ^ 28 * 30 := by
  have hs : σ 1 30 = 72 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_1 : σ 1 3 = 4 := by simpa using hs_1
    have hacc_1 : σ 1 6 = 12 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    have hs_2 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_2 : σ 1 5 = 6 := by simpa using hs_2
    have hacc_2 : σ 1 30 = 72 := by
      rw [show (30 : ℕ) = 6 * 5 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact robin_shell_n16
  · exact robin_shell_n17
  · exact robin_shell_n18
  · exact robin_shell_n19
  · exact robin_shell_n20
  · exact robin_shell_n21
  · exact robin_shell_n22
  · exact robin_shell_n23
  · exact robin_shell_n24
  · exact robin_shell_n25
  · exact robin_shell_n26
  · exact robin_shell_n27
  · exact robin_shell_n28
  · exact robin_shell_n29
  · exact robin_shell_n30
