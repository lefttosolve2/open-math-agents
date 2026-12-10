import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Formal Proof of `RiemannHypothesis.lagarias_criterion_rhs.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`
-/

open scoped ArithmeticFunction.sigma

lemma robin_shell_n61 : (σ 1 61 * 55440) ^ 28 * 55440 < (232128 * 61) ^ 28 * 61 := by
  have hs : σ 1 61 = 62 := by
    have hs_0 : σ 1 (61 ^ 1) = 62 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 61)]
      norm_num
    have hq_0 : σ 1 61 = 62 := by simpa using hs_0
    have hacc_0 : σ 1 61 = 62 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n62 : (σ 1 62 * 55440) ^ 28 * 55440 < (232128 * 62) ^ 28 * 62 := by
  have hs : σ 1 62 = 96 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (31 ^ 1) = 32 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 31)]
      norm_num
    have hq_1 : σ 1 31 = 32 := by simpa using hs_1
    have hacc_1 : σ 1 62 = 96 := by
      rw [show (62 : ℕ) = 2 * 31 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n63 : (σ 1 63 * 55440) ^ 28 * 55440 < (232128 * 63) ^ 28 * 63 := by
  have hs : σ 1 63 = 104 := by
    have hs_0 : σ 1 (3 ^ 2) = 13 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 9 = 13 := by simpa using hs_0
    have hacc_0 : σ 1 9 = 13 := hq_0
    have hs_1 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_1 : σ 1 7 = 8 := by simpa using hs_1
    have hacc_1 : σ 1 63 = 104 := by
      rw [show (63 : ℕ) = 9 * 7 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n64 : (σ 1 64 * 55440) ^ 28 * 55440 < (232128 * 64) ^ 28 * 64 := by
  have hs : σ 1 64 = 127 := by
    have hs_0 : σ 1 (2 ^ 6) = 127 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 64 = 127 := by simpa using hs_0
    have hacc_0 : σ 1 64 = 127 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n65 : (σ 1 65 * 55440) ^ 28 * 55440 < (232128 * 65) ^ 28 * 65 := by
  have hs : σ 1 65 = 84 := by
    have hs_0 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_0 : σ 1 5 = 6 := by simpa using hs_0
    have hacc_0 : σ 1 5 = 6 := hq_0
    have hs_1 : σ 1 (13 ^ 1) = 14 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 13)]
      norm_num
    have hq_1 : σ 1 13 = 14 := by simpa using hs_1
    have hacc_1 : σ 1 65 = 84 := by
      rw [show (65 : ℕ) = 5 * 13 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n66 : (σ 1 66 * 55440) ^ 28 * 55440 < (232128 * 66) ^ 28 * 66 := by
  have hs : σ 1 66 = 144 := by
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
    have hs_2 : σ 1 (11 ^ 1) = 12 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 11)]
      norm_num
    have hq_2 : σ 1 11 = 12 := by simpa using hs_2
    have hacc_2 : σ 1 66 = 144 := by
      rw [show (66 : ℕ) = 6 * 11 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n67 : (σ 1 67 * 55440) ^ 28 * 55440 < (232128 * 67) ^ 28 * 67 := by
  have hs : σ 1 67 = 68 := by
    have hs_0 : σ 1 (67 ^ 1) = 68 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 67)]
      norm_num
    have hq_0 : σ 1 67 = 68 := by simpa using hs_0
    have hacc_0 : σ 1 67 = 68 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n68 : (σ 1 68 * 55440) ^ 28 * 55440 < (232128 * 68) ^ 28 * 68 := by
  have hs : σ 1 68 = 126 := by
    have hs_0 : σ 1 (2 ^ 2) = 7 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 4 = 7 := by simpa using hs_0
    have hacc_0 : σ 1 4 = 7 := hq_0
    have hs_1 : σ 1 (17 ^ 1) = 18 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 17)]
      norm_num
    have hq_1 : σ 1 17 = 18 := by simpa using hs_1
    have hacc_1 : σ 1 68 = 126 := by
      rw [show (68 : ℕ) = 4 * 17 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n69 : (σ 1 69 * 55440) ^ 28 * 55440 < (232128 * 69) ^ 28 * 69 := by
  have hs : σ 1 69 = 96 := by
    have hs_0 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 3 = 4 := by simpa using hs_0
    have hacc_0 : σ 1 3 = 4 := hq_0
    have hs_1 : σ 1 (23 ^ 1) = 24 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 23)]
      norm_num
    have hq_1 : σ 1 23 = 24 := by simpa using hs_1
    have hacc_1 : σ 1 69 = 96 := by
      rw [show (69 : ℕ) = 3 * 23 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n70 : (σ 1 70 * 55440) ^ 28 * 55440 < (232128 * 70) ^ 28 * 70 := by
  have hs : σ 1 70 = 144 := by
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
    have hs_2 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_2 : σ 1 7 = 8 := by simpa using hs_2
    have hacc_2 : σ 1 70 = 144 := by
      rw [show (70 : ℕ) = 10 * 7 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n71 : (σ 1 71 * 55440) ^ 28 * 55440 < (232128 * 71) ^ 28 * 71 := by
  have hs : σ 1 71 = 72 := by
    have hs_0 : σ 1 (71 ^ 1) = 72 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 71)]
      norm_num
    have hq_0 : σ 1 71 = 72 := by simpa using hs_0
    have hacc_0 : σ 1 71 = 72 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n72 : (σ 1 72 * 55440) ^ 28 * 55440 < (232128 * 72) ^ 28 * 72 := by
  have hs : σ 1 72 = 195 := by
    have hs_0 : σ 1 (2 ^ 3) = 15 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 8 = 15 := by simpa using hs_0
    have hacc_0 : σ 1 8 = 15 := hq_0
    have hs_1 : σ 1 (3 ^ 2) = 13 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_1 : σ 1 9 = 13 := by simpa using hs_1
    have hacc_1 : σ 1 72 = 195 := by
      rw [show (72 : ℕ) = 8 * 9 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n73 : (σ 1 73 * 55440) ^ 28 * 55440 < (232128 * 73) ^ 28 * 73 := by
  have hs : σ 1 73 = 74 := by
    have hs_0 : σ 1 (73 ^ 1) = 74 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 73)]
      norm_num
    have hq_0 : σ 1 73 = 74 := by simpa using hs_0
    have hacc_0 : σ 1 73 = 74 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n74 : (σ 1 74 * 55440) ^ 28 * 55440 < (232128 * 74) ^ 28 * 74 := by
  have hs : σ 1 74 = 114 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (37 ^ 1) = 38 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 37)]
      norm_num
    have hq_1 : σ 1 37 = 38 := by simpa using hs_1
    have hacc_1 : σ 1 74 = 114 := by
      rw [show (74 : ℕ) = 2 * 37 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n75 : (σ 1 75 * 55440) ^ 28 * 55440 < (232128 * 75) ^ 28 * 75 := by
  have hs : σ 1 75 = 124 := by
    have hs_0 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 3 = 4 := by simpa using hs_0
    have hacc_0 : σ 1 3 = 4 := hq_0
    have hs_1 : σ 1 (5 ^ 2) = 31 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_1 : σ 1 25 = 31 := by simpa using hs_1
    have hacc_1 : σ 1 75 = 124 := by
      rw [show (75 : ℕ) = 3 * 25 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact robin_shell_n61
  · exact robin_shell_n62
  · exact robin_shell_n63
  · exact robin_shell_n64
  · exact robin_shell_n65
  · exact robin_shell_n66
  · exact robin_shell_n67
  · exact robin_shell_n68
  · exact robin_shell_n69
  · exact robin_shell_n70
  · exact robin_shell_n71
  · exact robin_shell_n72
  · exact robin_shell_n73
  · exact robin_shell_n74
  · exact robin_shell_n75
