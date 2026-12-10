import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Formal Proof of `RiemannHypothesis.lagarias_criterion_rhs.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`
-/

open scoped ArithmeticFunction.sigma

lemma robin_shell_n331 : (σ 1 331 * 55440) ^ 28 * 55440 < (232128 * 331) ^ 28 * 331 := by
  have hs : σ 1 331 = 332 := by
    have hs_0 : σ 1 (331 ^ 1) = 332 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 331)]
      norm_num
    have hq_0 : σ 1 331 = 332 := by simpa using hs_0
    have hacc_0 : σ 1 331 = 332 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n332 : (σ 1 332 * 55440) ^ 28 * 55440 < (232128 * 332) ^ 28 * 332 := by
  have hs : σ 1 332 = 588 := by
    have hs_0 : σ 1 (2 ^ 2) = 7 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 4 = 7 := by simpa using hs_0
    have hacc_0 : σ 1 4 = 7 := hq_0
    have hs_1 : σ 1 (83 ^ 1) = 84 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 83)]
      norm_num
    have hq_1 : σ 1 83 = 84 := by simpa using hs_1
    have hacc_1 : σ 1 332 = 588 := by
      rw [show (332 : ℕ) = 4 * 83 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n333 : (σ 1 333 * 55440) ^ 28 * 55440 < (232128 * 333) ^ 28 * 333 := by
  have hs : σ 1 333 = 494 := by
    have hs_0 : σ 1 (3 ^ 2) = 13 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 9 = 13 := by simpa using hs_0
    have hacc_0 : σ 1 9 = 13 := hq_0
    have hs_1 : σ 1 (37 ^ 1) = 38 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 37)]
      norm_num
    have hq_1 : σ 1 37 = 38 := by simpa using hs_1
    have hacc_1 : σ 1 333 = 494 := by
      rw [show (333 : ℕ) = 9 * 37 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n334 : (σ 1 334 * 55440) ^ 28 * 55440 < (232128 * 334) ^ 28 * 334 := by
  have hs : σ 1 334 = 504 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (167 ^ 1) = 168 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 167)]
      norm_num
    have hq_1 : σ 1 167 = 168 := by simpa using hs_1
    have hacc_1 : σ 1 334 = 504 := by
      rw [show (334 : ℕ) = 2 * 167 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n335 : (σ 1 335 * 55440) ^ 28 * 55440 < (232128 * 335) ^ 28 * 335 := by
  have hs : σ 1 335 = 408 := by
    have hs_0 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_0 : σ 1 5 = 6 := by simpa using hs_0
    have hacc_0 : σ 1 5 = 6 := hq_0
    have hs_1 : σ 1 (67 ^ 1) = 68 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 67)]
      norm_num
    have hq_1 : σ 1 67 = 68 := by simpa using hs_1
    have hacc_1 : σ 1 335 = 408 := by
      rw [show (335 : ℕ) = 5 * 67 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n336 : (σ 1 336 * 55440) ^ 28 * 55440 < (232128 * 336) ^ 28 * 336 := by
  have hs : σ 1 336 = 992 := by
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
    have hs_2 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_2 : σ 1 7 = 8 := by simpa using hs_2
    have hacc_2 : σ 1 336 = 992 := by
      rw [show (336 : ℕ) = 48 * 7 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n337 : (σ 1 337 * 55440) ^ 28 * 55440 < (232128 * 337) ^ 28 * 337 := by
  have hs : σ 1 337 = 338 := by
    have hs_0 : σ 1 (337 ^ 1) = 338 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 337)]
      norm_num
    have hq_0 : σ 1 337 = 338 := by simpa using hs_0
    have hacc_0 : σ 1 337 = 338 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n338 : (σ 1 338 * 55440) ^ 28 * 55440 < (232128 * 338) ^ 28 * 338 := by
  have hs : σ 1 338 = 549 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (13 ^ 2) = 183 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 13)]
      norm_num
    have hq_1 : σ 1 169 = 183 := by simpa using hs_1
    have hacc_1 : σ 1 338 = 549 := by
      rw [show (338 : ℕ) = 2 * 169 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n339 : (σ 1 339 * 55440) ^ 28 * 55440 < (232128 * 339) ^ 28 * 339 := by
  have hs : σ 1 339 = 456 := by
    have hs_0 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 3 = 4 := by simpa using hs_0
    have hacc_0 : σ 1 3 = 4 := hq_0
    have hs_1 : σ 1 (113 ^ 1) = 114 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 113)]
      norm_num
    have hq_1 : σ 1 113 = 114 := by simpa using hs_1
    have hacc_1 : σ 1 339 = 456 := by
      rw [show (339 : ℕ) = 3 * 113 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n340 : (σ 1 340 * 55440) ^ 28 * 55440 < (232128 * 340) ^ 28 * 340 := by
  have hs : σ 1 340 = 756 := by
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
    have hs_2 : σ 1 (17 ^ 1) = 18 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 17)]
      norm_num
    have hq_2 : σ 1 17 = 18 := by simpa using hs_2
    have hacc_2 : σ 1 340 = 756 := by
      rw [show (340 : ℕ) = 20 * 17 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n341 : (σ 1 341 * 55440) ^ 28 * 55440 < (232128 * 341) ^ 28 * 341 := by
  have hs : σ 1 341 = 384 := by
    have hs_0 : σ 1 (11 ^ 1) = 12 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 11)]
      norm_num
    have hq_0 : σ 1 11 = 12 := by simpa using hs_0
    have hacc_0 : σ 1 11 = 12 := hq_0
    have hs_1 : σ 1 (31 ^ 1) = 32 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 31)]
      norm_num
    have hq_1 : σ 1 31 = 32 := by simpa using hs_1
    have hacc_1 : σ 1 341 = 384 := by
      rw [show (341 : ℕ) = 11 * 31 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n342 : (σ 1 342 * 55440) ^ 28 * 55440 < (232128 * 342) ^ 28 * 342 := by
  have hs : σ 1 342 = 780 := by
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
    have hs_2 : σ 1 (19 ^ 1) = 20 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 19)]
      norm_num
    have hq_2 : σ 1 19 = 20 := by simpa using hs_2
    have hacc_2 : σ 1 342 = 780 := by
      rw [show (342 : ℕ) = 18 * 19 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n343 : (σ 1 343 * 55440) ^ 28 * 55440 < (232128 * 343) ^ 28 * 343 := by
  have hs : σ 1 343 = 400 := by
    have hs_0 : σ 1 (7 ^ 3) = 400 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_0 : σ 1 343 = 400 := by simpa using hs_0
    have hacc_0 : σ 1 343 = 400 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n344 : (σ 1 344 * 55440) ^ 28 * 55440 < (232128 * 344) ^ 28 * 344 := by
  have hs : σ 1 344 = 660 := by
    have hs_0 : σ 1 (2 ^ 3) = 15 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 8 = 15 := by simpa using hs_0
    have hacc_0 : σ 1 8 = 15 := hq_0
    have hs_1 : σ 1 (43 ^ 1) = 44 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 43)]
      norm_num
    have hq_1 : σ 1 43 = 44 := by simpa using hs_1
    have hacc_1 : σ 1 344 = 660 := by
      rw [show (344 : ℕ) = 8 * 43 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n345 : (σ 1 345 * 55440) ^ 28 * 55440 < (232128 * 345) ^ 28 * 345 := by
  have hs : σ 1 345 = 576 := by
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
    have hs_2 : σ 1 (23 ^ 1) = 24 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 23)]
      norm_num
    have hq_2 : σ 1 23 = 24 := by simpa using hs_2
    have hacc_2 : σ 1 345 = 576 := by
      rw [show (345 : ℕ) = 15 * 23 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact robin_shell_n331
  · exact robin_shell_n332
  · exact robin_shell_n333
  · exact robin_shell_n334
  · exact robin_shell_n335
  · exact robin_shell_n336
  · exact robin_shell_n337
  · exact robin_shell_n338
  · exact robin_shell_n339
  · exact robin_shell_n340
  · exact robin_shell_n341
  · exact robin_shell_n342
  · exact robin_shell_n343
  · exact robin_shell_n344
  · exact robin_shell_n345
