import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Formal Proof of `RiemannHypothesis.lagarias_criterion_rhs.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`
-/

open scoped ArithmeticFunction.sigma

lemma robin_shell_n121 : (σ 1 121 * 55440) ^ 28 * 55440 < (232128 * 121) ^ 28 * 121 := by
  have hs : σ 1 121 = 133 := by
    have hs_0 : σ 1 (11 ^ 2) = 133 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 11)]
      norm_num
    have hq_0 : σ 1 121 = 133 := by simpa using hs_0
    have hacc_0 : σ 1 121 = 133 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n122 : (σ 1 122 * 55440) ^ 28 * 55440 < (232128 * 122) ^ 28 * 122 := by
  have hs : σ 1 122 = 186 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (61 ^ 1) = 62 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 61)]
      norm_num
    have hq_1 : σ 1 61 = 62 := by simpa using hs_1
    have hacc_1 : σ 1 122 = 186 := by
      rw [show (122 : ℕ) = 2 * 61 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n123 : (σ 1 123 * 55440) ^ 28 * 55440 < (232128 * 123) ^ 28 * 123 := by
  have hs : σ 1 123 = 168 := by
    have hs_0 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 3 = 4 := by simpa using hs_0
    have hacc_0 : σ 1 3 = 4 := hq_0
    have hs_1 : σ 1 (41 ^ 1) = 42 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 41)]
      norm_num
    have hq_1 : σ 1 41 = 42 := by simpa using hs_1
    have hacc_1 : σ 1 123 = 168 := by
      rw [show (123 : ℕ) = 3 * 41 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n124 : (σ 1 124 * 55440) ^ 28 * 55440 < (232128 * 124) ^ 28 * 124 := by
  have hs : σ 1 124 = 224 := by
    have hs_0 : σ 1 (2 ^ 2) = 7 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 4 = 7 := by simpa using hs_0
    have hacc_0 : σ 1 4 = 7 := hq_0
    have hs_1 : σ 1 (31 ^ 1) = 32 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 31)]
      norm_num
    have hq_1 : σ 1 31 = 32 := by simpa using hs_1
    have hacc_1 : σ 1 124 = 224 := by
      rw [show (124 : ℕ) = 4 * 31 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n125 : (σ 1 125 * 55440) ^ 28 * 55440 < (232128 * 125) ^ 28 * 125 := by
  have hs : σ 1 125 = 156 := by
    have hs_0 : σ 1 (5 ^ 3) = 156 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_0 : σ 1 125 = 156 := by simpa using hs_0
    have hacc_0 : σ 1 125 = 156 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n126 : (σ 1 126 * 55440) ^ 28 * 55440 < (232128 * 126) ^ 28 * 126 := by
  have hs : σ 1 126 = 312 := by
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
    have hs_2 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_2 : σ 1 7 = 8 := by simpa using hs_2
    have hacc_2 : σ 1 126 = 312 := by
      rw [show (126 : ℕ) = 18 * 7 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n127 : (σ 1 127 * 55440) ^ 28 * 55440 < (232128 * 127) ^ 28 * 127 := by
  have hs : σ 1 127 = 128 := by
    have hs_0 : σ 1 (127 ^ 1) = 128 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 127)]
      norm_num
    have hq_0 : σ 1 127 = 128 := by simpa using hs_0
    have hacc_0 : σ 1 127 = 128 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n128 : (σ 1 128 * 55440) ^ 28 * 55440 < (232128 * 128) ^ 28 * 128 := by
  have hs : σ 1 128 = 255 := by
    have hs_0 : σ 1 (2 ^ 7) = 255 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 128 = 255 := by simpa using hs_0
    have hacc_0 : σ 1 128 = 255 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n129 : (σ 1 129 * 55440) ^ 28 * 55440 < (232128 * 129) ^ 28 * 129 := by
  have hs : σ 1 129 = 176 := by
    have hs_0 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 3 = 4 := by simpa using hs_0
    have hacc_0 : σ 1 3 = 4 := hq_0
    have hs_1 : σ 1 (43 ^ 1) = 44 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 43)]
      norm_num
    have hq_1 : σ 1 43 = 44 := by simpa using hs_1
    have hacc_1 : σ 1 129 = 176 := by
      rw [show (129 : ℕ) = 3 * 43 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n130 : (σ 1 130 * 55440) ^ 28 * 55440 < (232128 * 130) ^ 28 * 130 := by
  have hs : σ 1 130 = 252 := by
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
    have hs_2 : σ 1 (13 ^ 1) = 14 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 13)]
      norm_num
    have hq_2 : σ 1 13 = 14 := by simpa using hs_2
    have hacc_2 : σ 1 130 = 252 := by
      rw [show (130 : ℕ) = 10 * 13 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n131 : (σ 1 131 * 55440) ^ 28 * 55440 < (232128 * 131) ^ 28 * 131 := by
  have hs : σ 1 131 = 132 := by
    have hs_0 : σ 1 (131 ^ 1) = 132 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 131)]
      norm_num
    have hq_0 : σ 1 131 = 132 := by simpa using hs_0
    have hacc_0 : σ 1 131 = 132 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n132 : (σ 1 132 * 55440) ^ 28 * 55440 < (232128 * 132) ^ 28 * 132 := by
  have hs : σ 1 132 = 336 := by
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
    have hs_2 : σ 1 (11 ^ 1) = 12 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 11)]
      norm_num
    have hq_2 : σ 1 11 = 12 := by simpa using hs_2
    have hacc_2 : σ 1 132 = 336 := by
      rw [show (132 : ℕ) = 12 * 11 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n133 : (σ 1 133 * 55440) ^ 28 * 55440 < (232128 * 133) ^ 28 * 133 := by
  have hs : σ 1 133 = 160 := by
    have hs_0 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_0 : σ 1 7 = 8 := by simpa using hs_0
    have hacc_0 : σ 1 7 = 8 := hq_0
    have hs_1 : σ 1 (19 ^ 1) = 20 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 19)]
      norm_num
    have hq_1 : σ 1 19 = 20 := by simpa using hs_1
    have hacc_1 : σ 1 133 = 160 := by
      rw [show (133 : ℕ) = 7 * 19 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n134 : (σ 1 134 * 55440) ^ 28 * 55440 < (232128 * 134) ^ 28 * 134 := by
  have hs : σ 1 134 = 204 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (67 ^ 1) = 68 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 67)]
      norm_num
    have hq_1 : σ 1 67 = 68 := by simpa using hs_1
    have hacc_1 : σ 1 134 = 204 := by
      rw [show (134 : ℕ) = 2 * 67 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n135 : (σ 1 135 * 55440) ^ 28 * 55440 < (232128 * 135) ^ 28 * 135 := by
  have hs : σ 1 135 = 240 := by
    have hs_0 : σ 1 (3 ^ 3) = 40 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 27 = 40 := by simpa using hs_0
    have hacc_0 : σ 1 27 = 40 := hq_0
    have hs_1 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_1 : σ 1 5 = 6 := by simpa using hs_1
    have hacc_1 : σ 1 135 = 240 := by
      rw [show (135 : ℕ) = 27 * 5 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact robin_shell_n121
  · exact robin_shell_n122
  · exact robin_shell_n123
  · exact robin_shell_n124
  · exact robin_shell_n125
  · exact robin_shell_n126
  · exact robin_shell_n127
  · exact robin_shell_n128
  · exact robin_shell_n129
  · exact robin_shell_n130
  · exact robin_shell_n131
  · exact robin_shell_n132
  · exact robin_shell_n133
  · exact robin_shell_n134
  · exact robin_shell_n135
