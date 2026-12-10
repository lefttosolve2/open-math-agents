import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Formal Proof of `RiemannHypothesis.lagarias_criterion_rhs.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`
-/

open scoped ArithmeticFunction.sigma

lemma robin_shell_n226 : (σ 1 226 * 55440) ^ 28 * 55440 < (232128 * 226) ^ 28 * 226 := by
  have hs : σ 1 226 = 342 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (113 ^ 1) = 114 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 113)]
      norm_num
    have hq_1 : σ 1 113 = 114 := by simpa using hs_1
    have hacc_1 : σ 1 226 = 342 := by
      rw [show (226 : ℕ) = 2 * 113 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n227 : (σ 1 227 * 55440) ^ 28 * 55440 < (232128 * 227) ^ 28 * 227 := by
  have hs : σ 1 227 = 228 := by
    have hs_0 : σ 1 (227 ^ 1) = 228 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 227)]
      norm_num
    have hq_0 : σ 1 227 = 228 := by simpa using hs_0
    have hacc_0 : σ 1 227 = 228 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n228 : (σ 1 228 * 55440) ^ 28 * 55440 < (232128 * 228) ^ 28 * 228 := by
  have hs : σ 1 228 = 560 := by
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
    have hs_2 : σ 1 (19 ^ 1) = 20 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 19)]
      norm_num
    have hq_2 : σ 1 19 = 20 := by simpa using hs_2
    have hacc_2 : σ 1 228 = 560 := by
      rw [show (228 : ℕ) = 12 * 19 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n229 : (σ 1 229 * 55440) ^ 28 * 55440 < (232128 * 229) ^ 28 * 229 := by
  have hs : σ 1 229 = 230 := by
    have hs_0 : σ 1 (229 ^ 1) = 230 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 229)]
      norm_num
    have hq_0 : σ 1 229 = 230 := by simpa using hs_0
    have hacc_0 : σ 1 229 = 230 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n230 : (σ 1 230 * 55440) ^ 28 * 55440 < (232128 * 230) ^ 28 * 230 := by
  have hs : σ 1 230 = 432 := by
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
    have hs_2 : σ 1 (23 ^ 1) = 24 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 23)]
      norm_num
    have hq_2 : σ 1 23 = 24 := by simpa using hs_2
    have hacc_2 : σ 1 230 = 432 := by
      rw [show (230 : ℕ) = 10 * 23 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n231 : (σ 1 231 * 55440) ^ 28 * 55440 < (232128 * 231) ^ 28 * 231 := by
  have hs : σ 1 231 = 384 := by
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
    have hs_2 : σ 1 (11 ^ 1) = 12 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 11)]
      norm_num
    have hq_2 : σ 1 11 = 12 := by simpa using hs_2
    have hacc_2 : σ 1 231 = 384 := by
      rw [show (231 : ℕ) = 21 * 11 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n232 : (σ 1 232 * 55440) ^ 28 * 55440 < (232128 * 232) ^ 28 * 232 := by
  have hs : σ 1 232 = 450 := by
    have hs_0 : σ 1 (2 ^ 3) = 15 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 8 = 15 := by simpa using hs_0
    have hacc_0 : σ 1 8 = 15 := hq_0
    have hs_1 : σ 1 (29 ^ 1) = 30 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 29)]
      norm_num
    have hq_1 : σ 1 29 = 30 := by simpa using hs_1
    have hacc_1 : σ 1 232 = 450 := by
      rw [show (232 : ℕ) = 8 * 29 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n233 : (σ 1 233 * 55440) ^ 28 * 55440 < (232128 * 233) ^ 28 * 233 := by
  have hs : σ 1 233 = 234 := by
    have hs_0 : σ 1 (233 ^ 1) = 234 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 233)]
      norm_num
    have hq_0 : σ 1 233 = 234 := by simpa using hs_0
    have hacc_0 : σ 1 233 = 234 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n234 : (σ 1 234 * 55440) ^ 28 * 55440 < (232128 * 234) ^ 28 * 234 := by
  have hs : σ 1 234 = 546 := by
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
    have hs_2 : σ 1 (13 ^ 1) = 14 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 13)]
      norm_num
    have hq_2 : σ 1 13 = 14 := by simpa using hs_2
    have hacc_2 : σ 1 234 = 546 := by
      rw [show (234 : ℕ) = 18 * 13 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n235 : (σ 1 235 * 55440) ^ 28 * 55440 < (232128 * 235) ^ 28 * 235 := by
  have hs : σ 1 235 = 288 := by
    have hs_0 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_0 : σ 1 5 = 6 := by simpa using hs_0
    have hacc_0 : σ 1 5 = 6 := hq_0
    have hs_1 : σ 1 (47 ^ 1) = 48 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 47)]
      norm_num
    have hq_1 : σ 1 47 = 48 := by simpa using hs_1
    have hacc_1 : σ 1 235 = 288 := by
      rw [show (235 : ℕ) = 5 * 47 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n236 : (σ 1 236 * 55440) ^ 28 * 55440 < (232128 * 236) ^ 28 * 236 := by
  have hs : σ 1 236 = 420 := by
    have hs_0 : σ 1 (2 ^ 2) = 7 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 4 = 7 := by simpa using hs_0
    have hacc_0 : σ 1 4 = 7 := hq_0
    have hs_1 : σ 1 (59 ^ 1) = 60 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 59)]
      norm_num
    have hq_1 : σ 1 59 = 60 := by simpa using hs_1
    have hacc_1 : σ 1 236 = 420 := by
      rw [show (236 : ℕ) = 4 * 59 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n237 : (σ 1 237 * 55440) ^ 28 * 55440 < (232128 * 237) ^ 28 * 237 := by
  have hs : σ 1 237 = 320 := by
    have hs_0 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 3 = 4 := by simpa using hs_0
    have hacc_0 : σ 1 3 = 4 := hq_0
    have hs_1 : σ 1 (79 ^ 1) = 80 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 79)]
      norm_num
    have hq_1 : σ 1 79 = 80 := by simpa using hs_1
    have hacc_1 : σ 1 237 = 320 := by
      rw [show (237 : ℕ) = 3 * 79 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n238 : (σ 1 238 * 55440) ^ 28 * 55440 < (232128 * 238) ^ 28 * 238 := by
  have hs : σ 1 238 = 432 := by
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
    have hs_2 : σ 1 (17 ^ 1) = 18 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 17)]
      norm_num
    have hq_2 : σ 1 17 = 18 := by simpa using hs_2
    have hacc_2 : σ 1 238 = 432 := by
      rw [show (238 : ℕ) = 14 * 17 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n239 : (σ 1 239 * 55440) ^ 28 * 55440 < (232128 * 239) ^ 28 * 239 := by
  have hs : σ 1 239 = 240 := by
    have hs_0 : σ 1 (239 ^ 1) = 240 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 239)]
      norm_num
    have hq_0 : σ 1 239 = 240 := by simpa using hs_0
    have hacc_0 : σ 1 239 = 240 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n240 : (σ 1 240 * 55440) ^ 28 * 55440 < (232128 * 240) ^ 28 * 240 := by
  have hs : σ 1 240 = 744 := by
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
    have hs_2 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_2 : σ 1 5 = 6 := by simpa using hs_2
    have hacc_2 : σ 1 240 = 744 := by
      rw [show (240 : ℕ) = 48 * 5 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact robin_shell_n226
  · exact robin_shell_n227
  · exact robin_shell_n228
  · exact robin_shell_n229
  · exact robin_shell_n230
  · exact robin_shell_n231
  · exact robin_shell_n232
  · exact robin_shell_n233
  · exact robin_shell_n234
  · exact robin_shell_n235
  · exact robin_shell_n236
  · exact robin_shell_n237
  · exact robin_shell_n238
  · exact robin_shell_n239
  · exact robin_shell_n240
