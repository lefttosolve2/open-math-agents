import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Formal Proof of `RiemannHypothesis.lagarias_criterion_rhs.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`
-/

open scoped ArithmeticFunction.sigma

lemma robin_shell_n271 : (σ 1 271 * 55440) ^ 28 * 55440 < (232128 * 271) ^ 28 * 271 := by
  have hs : σ 1 271 = 272 := by
    have hs_0 : σ 1 (271 ^ 1) = 272 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 271)]
      norm_num
    have hq_0 : σ 1 271 = 272 := by simpa using hs_0
    have hacc_0 : σ 1 271 = 272 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n272 : (σ 1 272 * 55440) ^ 28 * 55440 < (232128 * 272) ^ 28 * 272 := by
  have hs : σ 1 272 = 558 := by
    have hs_0 : σ 1 (2 ^ 4) = 31 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 16 = 31 := by simpa using hs_0
    have hacc_0 : σ 1 16 = 31 := hq_0
    have hs_1 : σ 1 (17 ^ 1) = 18 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 17)]
      norm_num
    have hq_1 : σ 1 17 = 18 := by simpa using hs_1
    have hacc_1 : σ 1 272 = 558 := by
      rw [show (272 : ℕ) = 16 * 17 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n273 : (σ 1 273 * 55440) ^ 28 * 55440 < (232128 * 273) ^ 28 * 273 := by
  have hs : σ 1 273 = 448 := by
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
    have hs_2 : σ 1 (13 ^ 1) = 14 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 13)]
      norm_num
    have hq_2 : σ 1 13 = 14 := by simpa using hs_2
    have hacc_2 : σ 1 273 = 448 := by
      rw [show (273 : ℕ) = 21 * 13 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n274 : (σ 1 274 * 55440) ^ 28 * 55440 < (232128 * 274) ^ 28 * 274 := by
  have hs : σ 1 274 = 414 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (137 ^ 1) = 138 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 137)]
      norm_num
    have hq_1 : σ 1 137 = 138 := by simpa using hs_1
    have hacc_1 : σ 1 274 = 414 := by
      rw [show (274 : ℕ) = 2 * 137 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n275 : (σ 1 275 * 55440) ^ 28 * 55440 < (232128 * 275) ^ 28 * 275 := by
  have hs : σ 1 275 = 372 := by
    have hs_0 : σ 1 (5 ^ 2) = 31 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_0 : σ 1 25 = 31 := by simpa using hs_0
    have hacc_0 : σ 1 25 = 31 := hq_0
    have hs_1 : σ 1 (11 ^ 1) = 12 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 11)]
      norm_num
    have hq_1 : σ 1 11 = 12 := by simpa using hs_1
    have hacc_1 : σ 1 275 = 372 := by
      rw [show (275 : ℕ) = 25 * 11 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n276 : (σ 1 276 * 55440) ^ 28 * 55440 < (232128 * 276) ^ 28 * 276 := by
  have hs : σ 1 276 = 672 := by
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
    have hs_2 : σ 1 (23 ^ 1) = 24 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 23)]
      norm_num
    have hq_2 : σ 1 23 = 24 := by simpa using hs_2
    have hacc_2 : σ 1 276 = 672 := by
      rw [show (276 : ℕ) = 12 * 23 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n277 : (σ 1 277 * 55440) ^ 28 * 55440 < (232128 * 277) ^ 28 * 277 := by
  have hs : σ 1 277 = 278 := by
    have hs_0 : σ 1 (277 ^ 1) = 278 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 277)]
      norm_num
    have hq_0 : σ 1 277 = 278 := by simpa using hs_0
    have hacc_0 : σ 1 277 = 278 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n278 : (σ 1 278 * 55440) ^ 28 * 55440 < (232128 * 278) ^ 28 * 278 := by
  have hs : σ 1 278 = 420 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (139 ^ 1) = 140 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 139)]
      norm_num
    have hq_1 : σ 1 139 = 140 := by simpa using hs_1
    have hacc_1 : σ 1 278 = 420 := by
      rw [show (278 : ℕ) = 2 * 139 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n279 : (σ 1 279 * 55440) ^ 28 * 55440 < (232128 * 279) ^ 28 * 279 := by
  have hs : σ 1 279 = 416 := by
    have hs_0 : σ 1 (3 ^ 2) = 13 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 9 = 13 := by simpa using hs_0
    have hacc_0 : σ 1 9 = 13 := hq_0
    have hs_1 : σ 1 (31 ^ 1) = 32 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 31)]
      norm_num
    have hq_1 : σ 1 31 = 32 := by simpa using hs_1
    have hacc_1 : σ 1 279 = 416 := by
      rw [show (279 : ℕ) = 9 * 31 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n280 : (σ 1 280 * 55440) ^ 28 * 55440 < (232128 * 280) ^ 28 * 280 := by
  have hs : σ 1 280 = 720 := by
    have hs_0 : σ 1 (2 ^ 3) = 15 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 8 = 15 := by simpa using hs_0
    have hacc_0 : σ 1 8 = 15 := hq_0
    have hs_1 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_1 : σ 1 5 = 6 := by simpa using hs_1
    have hacc_1 : σ 1 40 = 90 := by
      rw [show (40 : ℕ) = 8 * 5 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    have hs_2 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_2 : σ 1 7 = 8 := by simpa using hs_2
    have hacc_2 : σ 1 280 = 720 := by
      rw [show (280 : ℕ) = 40 * 7 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n281 : (σ 1 281 * 55440) ^ 28 * 55440 < (232128 * 281) ^ 28 * 281 := by
  have hs : σ 1 281 = 282 := by
    have hs_0 : σ 1 (281 ^ 1) = 282 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 281)]
      norm_num
    have hq_0 : σ 1 281 = 282 := by simpa using hs_0
    have hacc_0 : σ 1 281 = 282 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n282 : (σ 1 282 * 55440) ^ 28 * 55440 < (232128 * 282) ^ 28 * 282 := by
  have hs : σ 1 282 = 576 := by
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
    have hs_2 : σ 1 (47 ^ 1) = 48 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 47)]
      norm_num
    have hq_2 : σ 1 47 = 48 := by simpa using hs_2
    have hacc_2 : σ 1 282 = 576 := by
      rw [show (282 : ℕ) = 6 * 47 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n283 : (σ 1 283 * 55440) ^ 28 * 55440 < (232128 * 283) ^ 28 * 283 := by
  have hs : σ 1 283 = 284 := by
    have hs_0 : σ 1 (283 ^ 1) = 284 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 283)]
      norm_num
    have hq_0 : σ 1 283 = 284 := by simpa using hs_0
    have hacc_0 : σ 1 283 = 284 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n284 : (σ 1 284 * 55440) ^ 28 * 55440 < (232128 * 284) ^ 28 * 284 := by
  have hs : σ 1 284 = 504 := by
    have hs_0 : σ 1 (2 ^ 2) = 7 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 4 = 7 := by simpa using hs_0
    have hacc_0 : σ 1 4 = 7 := hq_0
    have hs_1 : σ 1 (71 ^ 1) = 72 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 71)]
      norm_num
    have hq_1 : σ 1 71 = 72 := by simpa using hs_1
    have hacc_1 : σ 1 284 = 504 := by
      rw [show (284 : ℕ) = 4 * 71 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n285 : (σ 1 285 * 55440) ^ 28 * 55440 < (232128 * 285) ^ 28 * 285 := by
  have hs : σ 1 285 = 480 := by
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
    have hs_2 : σ 1 (19 ^ 1) = 20 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 19)]
      norm_num
    have hq_2 : σ 1 19 = 20 := by simpa using hs_2
    have hacc_2 : σ 1 285 = 480 := by
      rw [show (285 : ℕ) = 15 * 19 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact robin_shell_n271
  · exact robin_shell_n272
  · exact robin_shell_n273
  · exact robin_shell_n274
  · exact robin_shell_n275
  · exact robin_shell_n276
  · exact robin_shell_n277
  · exact robin_shell_n278
  · exact robin_shell_n279
  · exact robin_shell_n280
  · exact robin_shell_n281
  · exact robin_shell_n282
  · exact robin_shell_n283
  · exact robin_shell_n284
  · exact robin_shell_n285
