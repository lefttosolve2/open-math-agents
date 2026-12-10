import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Formal Proof of `RiemannHypothesis.lagarias_criterion_rhs.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`
-/

open scoped ArithmeticFunction.sigma

lemma robin_shell_n301 : (σ 1 301 * 55440) ^ 28 * 55440 < (232128 * 301) ^ 28 * 301 := by
  have hs : σ 1 301 = 352 := by
    have hs_0 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_0 : σ 1 7 = 8 := by simpa using hs_0
    have hacc_0 : σ 1 7 = 8 := hq_0
    have hs_1 : σ 1 (43 ^ 1) = 44 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 43)]
      norm_num
    have hq_1 : σ 1 43 = 44 := by simpa using hs_1
    have hacc_1 : σ 1 301 = 352 := by
      rw [show (301 : ℕ) = 7 * 43 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n302 : (σ 1 302 * 55440) ^ 28 * 55440 < (232128 * 302) ^ 28 * 302 := by
  have hs : σ 1 302 = 456 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (151 ^ 1) = 152 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 151)]
      norm_num
    have hq_1 : σ 1 151 = 152 := by simpa using hs_1
    have hacc_1 : σ 1 302 = 456 := by
      rw [show (302 : ℕ) = 2 * 151 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n303 : (σ 1 303 * 55440) ^ 28 * 55440 < (232128 * 303) ^ 28 * 303 := by
  have hs : σ 1 303 = 408 := by
    have hs_0 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 3 = 4 := by simpa using hs_0
    have hacc_0 : σ 1 3 = 4 := hq_0
    have hs_1 : σ 1 (101 ^ 1) = 102 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 101)]
      norm_num
    have hq_1 : σ 1 101 = 102 := by simpa using hs_1
    have hacc_1 : σ 1 303 = 408 := by
      rw [show (303 : ℕ) = 3 * 101 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n304 : (σ 1 304 * 55440) ^ 28 * 55440 < (232128 * 304) ^ 28 * 304 := by
  have hs : σ 1 304 = 620 := by
    have hs_0 : σ 1 (2 ^ 4) = 31 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 16 = 31 := by simpa using hs_0
    have hacc_0 : σ 1 16 = 31 := hq_0
    have hs_1 : σ 1 (19 ^ 1) = 20 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 19)]
      norm_num
    have hq_1 : σ 1 19 = 20 := by simpa using hs_1
    have hacc_1 : σ 1 304 = 620 := by
      rw [show (304 : ℕ) = 16 * 19 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n305 : (σ 1 305 * 55440) ^ 28 * 55440 < (232128 * 305) ^ 28 * 305 := by
  have hs : σ 1 305 = 372 := by
    have hs_0 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_0 : σ 1 5 = 6 := by simpa using hs_0
    have hacc_0 : σ 1 5 = 6 := hq_0
    have hs_1 : σ 1 (61 ^ 1) = 62 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 61)]
      norm_num
    have hq_1 : σ 1 61 = 62 := by simpa using hs_1
    have hacc_1 : σ 1 305 = 372 := by
      rw [show (305 : ℕ) = 5 * 61 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n306 : (σ 1 306 * 55440) ^ 28 * 55440 < (232128 * 306) ^ 28 * 306 := by
  have hs : σ 1 306 = 702 := by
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
    have hs_2 : σ 1 (17 ^ 1) = 18 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 17)]
      norm_num
    have hq_2 : σ 1 17 = 18 := by simpa using hs_2
    have hacc_2 : σ 1 306 = 702 := by
      rw [show (306 : ℕ) = 18 * 17 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n307 : (σ 1 307 * 55440) ^ 28 * 55440 < (232128 * 307) ^ 28 * 307 := by
  have hs : σ 1 307 = 308 := by
    have hs_0 : σ 1 (307 ^ 1) = 308 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 307)]
      norm_num
    have hq_0 : σ 1 307 = 308 := by simpa using hs_0
    have hacc_0 : σ 1 307 = 308 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n308 : (σ 1 308 * 55440) ^ 28 * 55440 < (232128 * 308) ^ 28 * 308 := by
  have hs : σ 1 308 = 672 := by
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
    have hs_2 : σ 1 (11 ^ 1) = 12 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 11)]
      norm_num
    have hq_2 : σ 1 11 = 12 := by simpa using hs_2
    have hacc_2 : σ 1 308 = 672 := by
      rw [show (308 : ℕ) = 28 * 11 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n309 : (σ 1 309 * 55440) ^ 28 * 55440 < (232128 * 309) ^ 28 * 309 := by
  have hs : σ 1 309 = 416 := by
    have hs_0 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 3 = 4 := by simpa using hs_0
    have hacc_0 : σ 1 3 = 4 := hq_0
    have hs_1 : σ 1 (103 ^ 1) = 104 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 103)]
      norm_num
    have hq_1 : σ 1 103 = 104 := by simpa using hs_1
    have hacc_1 : σ 1 309 = 416 := by
      rw [show (309 : ℕ) = 3 * 103 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n310 : (σ 1 310 * 55440) ^ 28 * 55440 < (232128 * 310) ^ 28 * 310 := by
  have hs : σ 1 310 = 576 := by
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
    have hs_2 : σ 1 (31 ^ 1) = 32 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 31)]
      norm_num
    have hq_2 : σ 1 31 = 32 := by simpa using hs_2
    have hacc_2 : σ 1 310 = 576 := by
      rw [show (310 : ℕ) = 10 * 31 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n311 : (σ 1 311 * 55440) ^ 28 * 55440 < (232128 * 311) ^ 28 * 311 := by
  have hs : σ 1 311 = 312 := by
    have hs_0 : σ 1 (311 ^ 1) = 312 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 311)]
      norm_num
    have hq_0 : σ 1 311 = 312 := by simpa using hs_0
    have hacc_0 : σ 1 311 = 312 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n312 : (σ 1 312 * 55440) ^ 28 * 55440 < (232128 * 312) ^ 28 * 312 := by
  have hs : σ 1 312 = 840 := by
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
    have hs_2 : σ 1 (13 ^ 1) = 14 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 13)]
      norm_num
    have hq_2 : σ 1 13 = 14 := by simpa using hs_2
    have hacc_2 : σ 1 312 = 840 := by
      rw [show (312 : ℕ) = 24 * 13 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n313 : (σ 1 313 * 55440) ^ 28 * 55440 < (232128 * 313) ^ 28 * 313 := by
  have hs : σ 1 313 = 314 := by
    have hs_0 : σ 1 (313 ^ 1) = 314 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 313)]
      norm_num
    have hq_0 : σ 1 313 = 314 := by simpa using hs_0
    have hacc_0 : σ 1 313 = 314 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n314 : (σ 1 314 * 55440) ^ 28 * 55440 < (232128 * 314) ^ 28 * 314 := by
  have hs : σ 1 314 = 474 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (157 ^ 1) = 158 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 157)]
      norm_num
    have hq_1 : σ 1 157 = 158 := by simpa using hs_1
    have hacc_1 : σ 1 314 = 474 := by
      rw [show (314 : ℕ) = 2 * 157 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n315 : (σ 1 315 * 55440) ^ 28 * 55440 < (232128 * 315) ^ 28 * 315 := by
  have hs : σ 1 315 = 624 := by
    have hs_0 : σ 1 (3 ^ 2) = 13 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 9 = 13 := by simpa using hs_0
    have hacc_0 : σ 1 9 = 13 := hq_0
    have hs_1 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_1 : σ 1 5 = 6 := by simpa using hs_1
    have hacc_1 : σ 1 45 = 78 := by
      rw [show (45 : ℕ) = 9 * 5 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    have hs_2 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_2 : σ 1 7 = 8 := by simpa using hs_2
    have hacc_2 : σ 1 315 = 624 := by
      rw [show (315 : ℕ) = 45 * 7 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact robin_shell_n301
  · exact robin_shell_n302
  · exact robin_shell_n303
  · exact robin_shell_n304
  · exact robin_shell_n305
  · exact robin_shell_n306
  · exact robin_shell_n307
  · exact robin_shell_n308
  · exact robin_shell_n309
  · exact robin_shell_n310
  · exact robin_shell_n311
  · exact robin_shell_n312
  · exact robin_shell_n313
  · exact robin_shell_n314
  · exact robin_shell_n315
