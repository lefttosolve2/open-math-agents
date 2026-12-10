import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Formal Proof of `RiemannHypothesis.lagarias_criterion_rhs.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`
-/

open scoped ArithmeticFunction.sigma

lemma robin_shell_n286 : (σ 1 286 * 55440) ^ 28 * 55440 < (232128 * 286) ^ 28 * 286 := by
  have hs : σ 1 286 = 504 := by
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
    have hs_2 : σ 1 (13 ^ 1) = 14 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 13)]
      norm_num
    have hq_2 : σ 1 13 = 14 := by simpa using hs_2
    have hacc_2 : σ 1 286 = 504 := by
      rw [show (286 : ℕ) = 22 * 13 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n287 : (σ 1 287 * 55440) ^ 28 * 55440 < (232128 * 287) ^ 28 * 287 := by
  have hs : σ 1 287 = 336 := by
    have hs_0 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_0 : σ 1 7 = 8 := by simpa using hs_0
    have hacc_0 : σ 1 7 = 8 := hq_0
    have hs_1 : σ 1 (41 ^ 1) = 42 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 41)]
      norm_num
    have hq_1 : σ 1 41 = 42 := by simpa using hs_1
    have hacc_1 : σ 1 287 = 336 := by
      rw [show (287 : ℕ) = 7 * 41 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n288 : (σ 1 288 * 55440) ^ 28 * 55440 < (232128 * 288) ^ 28 * 288 := by
  have hs : σ 1 288 = 819 := by
    have hs_0 : σ 1 (2 ^ 5) = 63 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 32 = 63 := by simpa using hs_0
    have hacc_0 : σ 1 32 = 63 := hq_0
    have hs_1 : σ 1 (3 ^ 2) = 13 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_1 : σ 1 9 = 13 := by simpa using hs_1
    have hacc_1 : σ 1 288 = 819 := by
      rw [show (288 : ℕ) = 32 * 9 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n289 : (σ 1 289 * 55440) ^ 28 * 55440 < (232128 * 289) ^ 28 * 289 := by
  have hs : σ 1 289 = 307 := by
    have hs_0 : σ 1 (17 ^ 2) = 307 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 17)]
      norm_num
    have hq_0 : σ 1 289 = 307 := by simpa using hs_0
    have hacc_0 : σ 1 289 = 307 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n290 : (σ 1 290 * 55440) ^ 28 * 55440 < (232128 * 290) ^ 28 * 290 := by
  have hs : σ 1 290 = 540 := by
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
    have hs_2 : σ 1 (29 ^ 1) = 30 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 29)]
      norm_num
    have hq_2 : σ 1 29 = 30 := by simpa using hs_2
    have hacc_2 : σ 1 290 = 540 := by
      rw [show (290 : ℕ) = 10 * 29 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n291 : (σ 1 291 * 55440) ^ 28 * 55440 < (232128 * 291) ^ 28 * 291 := by
  have hs : σ 1 291 = 392 := by
    have hs_0 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 3 = 4 := by simpa using hs_0
    have hacc_0 : σ 1 3 = 4 := hq_0
    have hs_1 : σ 1 (97 ^ 1) = 98 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 97)]
      norm_num
    have hq_1 : σ 1 97 = 98 := by simpa using hs_1
    have hacc_1 : σ 1 291 = 392 := by
      rw [show (291 : ℕ) = 3 * 97 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n292 : (σ 1 292 * 55440) ^ 28 * 55440 < (232128 * 292) ^ 28 * 292 := by
  have hs : σ 1 292 = 518 := by
    have hs_0 : σ 1 (2 ^ 2) = 7 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 4 = 7 := by simpa using hs_0
    have hacc_0 : σ 1 4 = 7 := hq_0
    have hs_1 : σ 1 (73 ^ 1) = 74 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 73)]
      norm_num
    have hq_1 : σ 1 73 = 74 := by simpa using hs_1
    have hacc_1 : σ 1 292 = 518 := by
      rw [show (292 : ℕ) = 4 * 73 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n293 : (σ 1 293 * 55440) ^ 28 * 55440 < (232128 * 293) ^ 28 * 293 := by
  have hs : σ 1 293 = 294 := by
    have hs_0 : σ 1 (293 ^ 1) = 294 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 293)]
      norm_num
    have hq_0 : σ 1 293 = 294 := by simpa using hs_0
    have hacc_0 : σ 1 293 = 294 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n294 : (σ 1 294 * 55440) ^ 28 * 55440 < (232128 * 294) ^ 28 * 294 := by
  have hs : σ 1 294 = 684 := by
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
    have hs_2 : σ 1 (7 ^ 2) = 57 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_2 : σ 1 49 = 57 := by simpa using hs_2
    have hacc_2 : σ 1 294 = 684 := by
      rw [show (294 : ℕ) = 6 * 49 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n295 : (σ 1 295 * 55440) ^ 28 * 55440 < (232128 * 295) ^ 28 * 295 := by
  have hs : σ 1 295 = 360 := by
    have hs_0 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_0 : σ 1 5 = 6 := by simpa using hs_0
    have hacc_0 : σ 1 5 = 6 := hq_0
    have hs_1 : σ 1 (59 ^ 1) = 60 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 59)]
      norm_num
    have hq_1 : σ 1 59 = 60 := by simpa using hs_1
    have hacc_1 : σ 1 295 = 360 := by
      rw [show (295 : ℕ) = 5 * 59 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n296 : (σ 1 296 * 55440) ^ 28 * 55440 < (232128 * 296) ^ 28 * 296 := by
  have hs : σ 1 296 = 570 := by
    have hs_0 : σ 1 (2 ^ 3) = 15 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 8 = 15 := by simpa using hs_0
    have hacc_0 : σ 1 8 = 15 := hq_0
    have hs_1 : σ 1 (37 ^ 1) = 38 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 37)]
      norm_num
    have hq_1 : σ 1 37 = 38 := by simpa using hs_1
    have hacc_1 : σ 1 296 = 570 := by
      rw [show (296 : ℕ) = 8 * 37 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n297 : (σ 1 297 * 55440) ^ 28 * 55440 < (232128 * 297) ^ 28 * 297 := by
  have hs : σ 1 297 = 480 := by
    have hs_0 : σ 1 (3 ^ 3) = 40 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 27 = 40 := by simpa using hs_0
    have hacc_0 : σ 1 27 = 40 := hq_0
    have hs_1 : σ 1 (11 ^ 1) = 12 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 11)]
      norm_num
    have hq_1 : σ 1 11 = 12 := by simpa using hs_1
    have hacc_1 : σ 1 297 = 480 := by
      rw [show (297 : ℕ) = 27 * 11 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n298 : (σ 1 298 * 55440) ^ 28 * 55440 < (232128 * 298) ^ 28 * 298 := by
  have hs : σ 1 298 = 450 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (149 ^ 1) = 150 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 149)]
      norm_num
    have hq_1 : σ 1 149 = 150 := by simpa using hs_1
    have hacc_1 : σ 1 298 = 450 := by
      rw [show (298 : ℕ) = 2 * 149 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n299 : (σ 1 299 * 55440) ^ 28 * 55440 < (232128 * 299) ^ 28 * 299 := by
  have hs : σ 1 299 = 336 := by
    have hs_0 : σ 1 (13 ^ 1) = 14 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 13)]
      norm_num
    have hq_0 : σ 1 13 = 14 := by simpa using hs_0
    have hacc_0 : σ 1 13 = 14 := hq_0
    have hs_1 : σ 1 (23 ^ 1) = 24 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 23)]
      norm_num
    have hq_1 : σ 1 23 = 24 := by simpa using hs_1
    have hacc_1 : σ 1 299 = 336 := by
      rw [show (299 : ℕ) = 13 * 23 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n300 : (σ 1 300 * 55440) ^ 28 * 55440 < (232128 * 300) ^ 28 * 300 := by
  have hs : σ 1 300 = 868 := by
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
    have hs_2 : σ 1 (5 ^ 2) = 31 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_2 : σ 1 25 = 31 := by simpa using hs_2
    have hacc_2 : σ 1 300 = 868 := by
      rw [show (300 : ℕ) = 12 * 25 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact robin_shell_n286
  · exact robin_shell_n287
  · exact robin_shell_n288
  · exact robin_shell_n289
  · exact robin_shell_n290
  · exact robin_shell_n291
  · exact robin_shell_n292
  · exact robin_shell_n293
  · exact robin_shell_n294
  · exact robin_shell_n295
  · exact robin_shell_n296
  · exact robin_shell_n297
  · exact robin_shell_n298
  · exact robin_shell_n299
  · exact robin_shell_n300
