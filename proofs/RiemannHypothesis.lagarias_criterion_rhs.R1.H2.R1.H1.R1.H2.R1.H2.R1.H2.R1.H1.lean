import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Formal Proof of `RiemannHypothesis.lagarias_criterion_rhs.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1`
-/

open scoped ArithmeticFunction.sigma

lemma robin_shell_n46 : (σ 1 46 * 55440) ^ 28 * 55440 < (232128 * 46) ^ 28 * 46 := by
  have hs : σ 1 46 = 72 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (23 ^ 1) = 24 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 23)]
      norm_num
    have hq_1 : σ 1 23 = 24 := by simpa using hs_1
    have hacc_1 : σ 1 46 = 72 := by
      rw [show (46 : ℕ) = 2 * 23 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n47 : (σ 1 47 * 55440) ^ 28 * 55440 < (232128 * 47) ^ 28 * 47 := by
  have hs : σ 1 47 = 48 := by
    have hs_0 : σ 1 (47 ^ 1) = 48 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 47)]
      norm_num
    have hq_0 : σ 1 47 = 48 := by simpa using hs_0
    have hacc_0 : σ 1 47 = 48 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n48 : (σ 1 48 * 55440) ^ 28 * 55440 < (232128 * 48) ^ 28 * 48 := by
  have hs : σ 1 48 = 124 := by
    have hs_0 : σ 1 (2 ^ 4) = 31 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 16 = 31 := by simpa using hs_0
    have hacc_0 : σ 1 16 = 31 := hq_0
    have hs_1 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_1 : σ 1 3 = 4 := by simpa using hs_1
    have hacc_1 : σ 1 48 = 124 := by
      rw [show (48 : ℕ) = 16 * 3 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n49 : (σ 1 49 * 55440) ^ 28 * 55440 < (232128 * 49) ^ 28 * 49 := by
  have hs : σ 1 49 = 57 := by
    have hs_0 : σ 1 (7 ^ 2) = 57 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_0 : σ 1 49 = 57 := by simpa using hs_0
    have hacc_0 : σ 1 49 = 57 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n50 : (σ 1 50 * 55440) ^ 28 * 55440 < (232128 * 50) ^ 28 * 50 := by
  have hs : σ 1 50 = 93 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (5 ^ 2) = 31 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_1 : σ 1 25 = 31 := by simpa using hs_1
    have hacc_1 : σ 1 50 = 93 := by
      rw [show (50 : ℕ) = 2 * 25 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n51 : (σ 1 51 * 55440) ^ 28 * 55440 < (232128 * 51) ^ 28 * 51 := by
  have hs : σ 1 51 = 72 := by
    have hs_0 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 3 = 4 := by simpa using hs_0
    have hacc_0 : σ 1 3 = 4 := hq_0
    have hs_1 : σ 1 (17 ^ 1) = 18 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 17)]
      norm_num
    have hq_1 : σ 1 17 = 18 := by simpa using hs_1
    have hacc_1 : σ 1 51 = 72 := by
      rw [show (51 : ℕ) = 3 * 17 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n52 : (σ 1 52 * 55440) ^ 28 * 55440 < (232128 * 52) ^ 28 * 52 := by
  have hs : σ 1 52 = 98 := by
    have hs_0 : σ 1 (2 ^ 2) = 7 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 4 = 7 := by simpa using hs_0
    have hacc_0 : σ 1 4 = 7 := hq_0
    have hs_1 : σ 1 (13 ^ 1) = 14 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 13)]
      norm_num
    have hq_1 : σ 1 13 = 14 := by simpa using hs_1
    have hacc_1 : σ 1 52 = 98 := by
      rw [show (52 : ℕ) = 4 * 13 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n53 : (σ 1 53 * 55440) ^ 28 * 55440 < (232128 * 53) ^ 28 * 53 := by
  have hs : σ 1 53 = 54 := by
    have hs_0 : σ 1 (53 ^ 1) = 54 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 53)]
      norm_num
    have hq_0 : σ 1 53 = 54 := by simpa using hs_0
    have hacc_0 : σ 1 53 = 54 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n54 : (σ 1 54 * 55440) ^ 28 * 55440 < (232128 * 54) ^ 28 * 54 := by
  have hs : σ 1 54 = 120 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (3 ^ 3) = 40 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_1 : σ 1 27 = 40 := by simpa using hs_1
    have hacc_1 : σ 1 54 = 120 := by
      rw [show (54 : ℕ) = 2 * 27 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n55 : (σ 1 55 * 55440) ^ 28 * 55440 < (232128 * 55) ^ 28 * 55 := by
  have hs : σ 1 55 = 72 := by
    have hs_0 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_0 : σ 1 5 = 6 := by simpa using hs_0
    have hacc_0 : σ 1 5 = 6 := hq_0
    have hs_1 : σ 1 (11 ^ 1) = 12 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 11)]
      norm_num
    have hq_1 : σ 1 11 = 12 := by simpa using hs_1
    have hacc_1 : σ 1 55 = 72 := by
      rw [show (55 : ℕ) = 5 * 11 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n56 : (σ 1 56 * 55440) ^ 28 * 55440 < (232128 * 56) ^ 28 * 56 := by
  have hs : σ 1 56 = 120 := by
    have hs_0 : σ 1 (2 ^ 3) = 15 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 8 = 15 := by simpa using hs_0
    have hacc_0 : σ 1 8 = 15 := hq_0
    have hs_1 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_1 : σ 1 7 = 8 := by simpa using hs_1
    have hacc_1 : σ 1 56 = 120 := by
      rw [show (56 : ℕ) = 8 * 7 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n57 : (σ 1 57 * 55440) ^ 28 * 55440 < (232128 * 57) ^ 28 * 57 := by
  have hs : σ 1 57 = 80 := by
    have hs_0 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 3 = 4 := by simpa using hs_0
    have hacc_0 : σ 1 3 = 4 := hq_0
    have hs_1 : σ 1 (19 ^ 1) = 20 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 19)]
      norm_num
    have hq_1 : σ 1 19 = 20 := by simpa using hs_1
    have hacc_1 : σ 1 57 = 80 := by
      rw [show (57 : ℕ) = 3 * 19 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n58 : (σ 1 58 * 55440) ^ 28 * 55440 < (232128 * 58) ^ 28 * 58 := by
  have hs : σ 1 58 = 90 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (29 ^ 1) = 30 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 29)]
      norm_num
    have hq_1 : σ 1 29 = 30 := by simpa using hs_1
    have hacc_1 : σ 1 58 = 90 := by
      rw [show (58 : ℕ) = 2 * 29 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n59 : (σ 1 59 * 55440) ^ 28 * 55440 < (232128 * 59) ^ 28 * 59 := by
  have hs : σ 1 59 = 60 := by
    have hs_0 : σ 1 (59 ^ 1) = 60 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 59)]
      norm_num
    have hq_0 : σ 1 59 = 60 := by simpa using hs_0
    have hacc_0 : σ 1 59 = 60 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n60 : (σ 1 60 * 55440) ^ 28 * 55440 < (232128 * 60) ^ 28 * 60 := by
  have hs : σ 1 60 = 168 := by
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
    have hs_2 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_2 : σ 1 5 = 6 := by simpa using hs_2
    have hacc_2 : σ 1 60 = 168 := by
      rw [show (60 : ℕ) = 12 * 5 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact robin_shell_n46
  · exact robin_shell_n47
  · exact robin_shell_n48
  · exact robin_shell_n49
  · exact robin_shell_n50
  · exact robin_shell_n51
  · exact robin_shell_n52
  · exact robin_shell_n53
  · exact robin_shell_n54
  · exact robin_shell_n55
  · exact robin_shell_n56
  · exact robin_shell_n57
  · exact robin_shell_n58
  · exact robin_shell_n59
  · exact robin_shell_n60
