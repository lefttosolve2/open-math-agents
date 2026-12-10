import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Formal Proof of `RiemannHypothesis.lagarias_criterion_rhs.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`
-/

open scoped ArithmeticFunction.sigma

lemma robin_shell_n211 : (σ 1 211 * 55440) ^ 28 * 55440 < (232128 * 211) ^ 28 * 211 := by
  have hs : σ 1 211 = 212 := by
    have hs_0 : σ 1 (211 ^ 1) = 212 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 211)]
      norm_num
    have hq_0 : σ 1 211 = 212 := by simpa using hs_0
    have hacc_0 : σ 1 211 = 212 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n212 : (σ 1 212 * 55440) ^ 28 * 55440 < (232128 * 212) ^ 28 * 212 := by
  have hs : σ 1 212 = 378 := by
    have hs_0 : σ 1 (2 ^ 2) = 7 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 4 = 7 := by simpa using hs_0
    have hacc_0 : σ 1 4 = 7 := hq_0
    have hs_1 : σ 1 (53 ^ 1) = 54 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 53)]
      norm_num
    have hq_1 : σ 1 53 = 54 := by simpa using hs_1
    have hacc_1 : σ 1 212 = 378 := by
      rw [show (212 : ℕ) = 4 * 53 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n213 : (σ 1 213 * 55440) ^ 28 * 55440 < (232128 * 213) ^ 28 * 213 := by
  have hs : σ 1 213 = 288 := by
    have hs_0 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 3 = 4 := by simpa using hs_0
    have hacc_0 : σ 1 3 = 4 := hq_0
    have hs_1 : σ 1 (71 ^ 1) = 72 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 71)]
      norm_num
    have hq_1 : σ 1 71 = 72 := by simpa using hs_1
    have hacc_1 : σ 1 213 = 288 := by
      rw [show (213 : ℕ) = 3 * 71 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n214 : (σ 1 214 * 55440) ^ 28 * 55440 < (232128 * 214) ^ 28 * 214 := by
  have hs : σ 1 214 = 324 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (107 ^ 1) = 108 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 107)]
      norm_num
    have hq_1 : σ 1 107 = 108 := by simpa using hs_1
    have hacc_1 : σ 1 214 = 324 := by
      rw [show (214 : ℕ) = 2 * 107 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n215 : (σ 1 215 * 55440) ^ 28 * 55440 < (232128 * 215) ^ 28 * 215 := by
  have hs : σ 1 215 = 264 := by
    have hs_0 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_0 : σ 1 5 = 6 := by simpa using hs_0
    have hacc_0 : σ 1 5 = 6 := hq_0
    have hs_1 : σ 1 (43 ^ 1) = 44 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 43)]
      norm_num
    have hq_1 : σ 1 43 = 44 := by simpa using hs_1
    have hacc_1 : σ 1 215 = 264 := by
      rw [show (215 : ℕ) = 5 * 43 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n216 : (σ 1 216 * 55440) ^ 28 * 55440 < (232128 * 216) ^ 28 * 216 := by
  have hs : σ 1 216 = 600 := by
    have hs_0 : σ 1 (2 ^ 3) = 15 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 8 = 15 := by simpa using hs_0
    have hacc_0 : σ 1 8 = 15 := hq_0
    have hs_1 : σ 1 (3 ^ 3) = 40 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_1 : σ 1 27 = 40 := by simpa using hs_1
    have hacc_1 : σ 1 216 = 600 := by
      rw [show (216 : ℕ) = 8 * 27 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n217 : (σ 1 217 * 55440) ^ 28 * 55440 < (232128 * 217) ^ 28 * 217 := by
  have hs : σ 1 217 = 256 := by
    have hs_0 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_0 : σ 1 7 = 8 := by simpa using hs_0
    have hacc_0 : σ 1 7 = 8 := hq_0
    have hs_1 : σ 1 (31 ^ 1) = 32 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 31)]
      norm_num
    have hq_1 : σ 1 31 = 32 := by simpa using hs_1
    have hacc_1 : σ 1 217 = 256 := by
      rw [show (217 : ℕ) = 7 * 31 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n218 : (σ 1 218 * 55440) ^ 28 * 55440 < (232128 * 218) ^ 28 * 218 := by
  have hs : σ 1 218 = 330 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (109 ^ 1) = 110 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 109)]
      norm_num
    have hq_1 : σ 1 109 = 110 := by simpa using hs_1
    have hacc_1 : σ 1 218 = 330 := by
      rw [show (218 : ℕ) = 2 * 109 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n219 : (σ 1 219 * 55440) ^ 28 * 55440 < (232128 * 219) ^ 28 * 219 := by
  have hs : σ 1 219 = 296 := by
    have hs_0 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 3 = 4 := by simpa using hs_0
    have hacc_0 : σ 1 3 = 4 := hq_0
    have hs_1 : σ 1 (73 ^ 1) = 74 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 73)]
      norm_num
    have hq_1 : σ 1 73 = 74 := by simpa using hs_1
    have hacc_1 : σ 1 219 = 296 := by
      rw [show (219 : ℕ) = 3 * 73 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n220 : (σ 1 220 * 55440) ^ 28 * 55440 < (232128 * 220) ^ 28 * 220 := by
  have hs : σ 1 220 = 504 := by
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
    have hs_2 : σ 1 (11 ^ 1) = 12 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 11)]
      norm_num
    have hq_2 : σ 1 11 = 12 := by simpa using hs_2
    have hacc_2 : σ 1 220 = 504 := by
      rw [show (220 : ℕ) = 20 * 11 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n221 : (σ 1 221 * 55440) ^ 28 * 55440 < (232128 * 221) ^ 28 * 221 := by
  have hs : σ 1 221 = 252 := by
    have hs_0 : σ 1 (13 ^ 1) = 14 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 13)]
      norm_num
    have hq_0 : σ 1 13 = 14 := by simpa using hs_0
    have hacc_0 : σ 1 13 = 14 := hq_0
    have hs_1 : σ 1 (17 ^ 1) = 18 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 17)]
      norm_num
    have hq_1 : σ 1 17 = 18 := by simpa using hs_1
    have hacc_1 : σ 1 221 = 252 := by
      rw [show (221 : ℕ) = 13 * 17 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n222 : (σ 1 222 * 55440) ^ 28 * 55440 < (232128 * 222) ^ 28 * 222 := by
  have hs : σ 1 222 = 456 := by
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
    have hs_2 : σ 1 (37 ^ 1) = 38 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 37)]
      norm_num
    have hq_2 : σ 1 37 = 38 := by simpa using hs_2
    have hacc_2 : σ 1 222 = 456 := by
      rw [show (222 : ℕ) = 6 * 37 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n223 : (σ 1 223 * 55440) ^ 28 * 55440 < (232128 * 223) ^ 28 * 223 := by
  have hs : σ 1 223 = 224 := by
    have hs_0 : σ 1 (223 ^ 1) = 224 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 223)]
      norm_num
    have hq_0 : σ 1 223 = 224 := by simpa using hs_0
    have hacc_0 : σ 1 223 = 224 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n224 : (σ 1 224 * 55440) ^ 28 * 55440 < (232128 * 224) ^ 28 * 224 := by
  have hs : σ 1 224 = 504 := by
    have hs_0 : σ 1 (2 ^ 5) = 63 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 32 = 63 := by simpa using hs_0
    have hacc_0 : σ 1 32 = 63 := hq_0
    have hs_1 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_1 : σ 1 7 = 8 := by simpa using hs_1
    have hacc_1 : σ 1 224 = 504 := by
      rw [show (224 : ℕ) = 32 * 7 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n225 : (σ 1 225 * 55440) ^ 28 * 55440 < (232128 * 225) ^ 28 * 225 := by
  have hs : σ 1 225 = 403 := by
    have hs_0 : σ 1 (3 ^ 2) = 13 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 9 = 13 := by simpa using hs_0
    have hacc_0 : σ 1 9 = 13 := hq_0
    have hs_1 : σ 1 (5 ^ 2) = 31 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_1 : σ 1 25 = 31 := by simpa using hs_1
    have hacc_1 : σ 1 225 = 403 := by
      rw [show (225 : ℕ) = 9 * 25 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact robin_shell_n211
  · exact robin_shell_n212
  · exact robin_shell_n213
  · exact robin_shell_n214
  · exact robin_shell_n215
  · exact robin_shell_n216
  · exact robin_shell_n217
  · exact robin_shell_n218
  · exact robin_shell_n219
  · exact robin_shell_n220
  · exact robin_shell_n221
  · exact robin_shell_n222
  · exact robin_shell_n223
  · exact robin_shell_n224
  · exact robin_shell_n225
