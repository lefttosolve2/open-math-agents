import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1
import Mathlib

/-!
# Formal Proof of `RiemannHypothesis.lagarias_criterion_rhs.R1.H2.R1.H1.R1.H1`
-/

open scoped ArithmeticFunction.sigma

lemma robin_shell_n1 : (σ 1 1 * 55440) ^ 28 * 55440 < (232128 * 1) ^ 28 * 1 := by
  have hs : σ 1 1 = 1 := by
    simp
  rw [hs]
  norm_num

lemma robin_shell_n2 : (σ 1 2 * 55440) ^ 28 * 55440 < (232128 * 2) ^ 28 * 2 := by
  have hs : σ 1 2 = 3 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n3 : (σ 1 3 * 55440) ^ 28 * 55440 < (232128 * 3) ^ 28 * 3 := by
  have hs : σ 1 3 = 4 := by
    have hs_0 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 3 = 4 := by simpa using hs_0
    have hacc_0 : σ 1 3 = 4 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n4 : (σ 1 4 * 55440) ^ 28 * 55440 < (232128 * 4) ^ 28 * 4 := by
  have hs : σ 1 4 = 7 := by
    have hs_0 : σ 1 (2 ^ 2) = 7 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 4 = 7 := by simpa using hs_0
    have hacc_0 : σ 1 4 = 7 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n5 : (σ 1 5 * 55440) ^ 28 * 55440 < (232128 * 5) ^ 28 * 5 := by
  have hs : σ 1 5 = 6 := by
    have hs_0 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_0 : σ 1 5 = 6 := by simpa using hs_0
    have hacc_0 : σ 1 5 = 6 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n6 : (σ 1 6 * 55440) ^ 28 * 55440 < (232128 * 6) ^ 28 * 6 := by
  have hs : σ 1 6 = 12 := by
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
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n7 : (σ 1 7 * 55440) ^ 28 * 55440 < (232128 * 7) ^ 28 * 7 := by
  have hs : σ 1 7 = 8 := by
    have hs_0 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_0 : σ 1 7 = 8 := by simpa using hs_0
    have hacc_0 : σ 1 7 = 8 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n8 : (σ 1 8 * 55440) ^ 28 * 55440 < (232128 * 8) ^ 28 * 8 := by
  have hs : σ 1 8 = 15 := by
    have hs_0 : σ 1 (2 ^ 3) = 15 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 8 = 15 := by simpa using hs_0
    have hacc_0 : σ 1 8 = 15 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n9 : (σ 1 9 * 55440) ^ 28 * 55440 < (232128 * 9) ^ 28 * 9 := by
  have hs : σ 1 9 = 13 := by
    have hs_0 : σ 1 (3 ^ 2) = 13 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 9 = 13 := by simpa using hs_0
    have hacc_0 : σ 1 9 = 13 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n10 : (σ 1 10 * 55440) ^ 28 * 55440 < (232128 * 10) ^ 28 * 10 := by
  have hs : σ 1 10 = 18 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_1 : σ 1 5 = 6 := by simpa using hs_1
    have hacc_1 : σ 1 10 = 18 := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n11 : (σ 1 11 * 55440) ^ 28 * 55440 < (232128 * 11) ^ 28 * 11 := by
  have hs : σ 1 11 = 12 := by
    have hs_0 : σ 1 (11 ^ 1) = 12 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 11)]
      norm_num
    have hq_0 : σ 1 11 = 12 := by simpa using hs_0
    have hacc_0 : σ 1 11 = 12 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n12 : (σ 1 12 * 55440) ^ 28 * 55440 < (232128 * 12) ^ 28 * 12 := by
  have hs : σ 1 12 = 28 := by
    have hs_0 : σ 1 (2 ^ 2) = 7 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 4 = 7 := by simpa using hs_0
    have hacc_0 : σ 1 4 = 7 := hq_0
    have hs_1 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_1 : σ 1 3 = 4 := by simpa using hs_1
    have hacc_1 : σ 1 12 = 28 := by
      rw [show (12 : ℕ) = 4 * 3 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n13 : (σ 1 13 * 55440) ^ 28 * 55440 < (232128 * 13) ^ 28 * 13 := by
  have hs : σ 1 13 = 14 := by
    have hs_0 : σ 1 (13 ^ 1) = 14 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 13)]
      norm_num
    have hq_0 : σ 1 13 = 14 := by simpa using hs_0
    have hacc_0 : σ 1 13 = 14 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n14 : (σ 1 14 * 55440) ^ 28 * 55440 < (232128 * 14) ^ 28 * 14 := by
  have hs : σ 1 14 = 24 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_1 : σ 1 7 = 8 := by simpa using hs_1
    have hacc_1 : σ 1 14 = 24 := by
      rw [show (14 : ℕ) = 2 * 7 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n15 : (σ 1 15 * 55440) ^ 28 * 55440 < (232128 * 15) ^ 28 * 15 := by
  have hs : σ 1 15 = 24 := by
    have hs_0 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 3 = 4 := by simpa using hs_0
    have hacc_0 : σ 1 3 = 4 := hq_0
    have hs_1 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_1 : σ 1 5 = 6 := by simpa using hs_1
    have hacc_1 : σ 1 15 = 24 := by
      rw [show (15 : ℕ) = 3 * 5 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact robin_shell_n1
  · exact robin_shell_n2
  · exact robin_shell_n3
  · exact robin_shell_n4
  · exact robin_shell_n5
  · exact robin_shell_n6
  · exact robin_shell_n7
  · exact robin_shell_n8
  · exact robin_shell_n9
  · exact robin_shell_n10
  · exact robin_shell_n11
  · exact robin_shell_n12
  · exact robin_shell_n13
  · exact robin_shell_n14
  · exact robin_shell_n15
