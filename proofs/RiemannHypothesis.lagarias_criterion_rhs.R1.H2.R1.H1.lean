import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1
import Mathlib

/-!
# Complete Proof of `RiemannHypothesis.lagarias_criterion_rhs.R1.H2.R1.H1` (`n ≤ 5040` Witness `55440` Certificate)
Proved unconditionally via `(2, 3, 5, 7)`-valuation envelope + `p ≥ 11` prime-tail compression,
reducing all `5040` cases to `14` explicit abundant champions.
-/

open Finset
open scoped ArithmeticFunction.sigma BigOperators

private lemma sigma_55440_eq : σ 1 55440 = 232128 := by
  have hs_0 : σ 1 (2 ^ 4) = 31 := by
    rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
    norm_num
  have hq_0 : σ 1 16 = 31 := by simpa using hs_0
  have hacc_0 : σ 1 16 = 31 := hq_0
  have hs_1 : σ 1 (3 ^ 2) = 13 := by
    rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
    norm_num
  have hq_1 : σ 1 9 = 13 := by simpa using hs_1
  have hacc_1 : σ 1 144 = 403 := by
    rw [show (144 : ℕ) = 16 * 9 by norm_num,
      (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
      hacc_0, hq_1]
    norm_num
  have hs_2 : σ 1 (5 ^ 1) = 6 := by
    rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num
  have hq_2 : σ 1 5 = 6 := by simpa using hs_2
  have hacc_2 : σ 1 720 = 2418 := by
    rw [show (720 : ℕ) = 144 * 5 by norm_num,
      (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
      hacc_1, hq_2]
    norm_num
  have hs_3 : σ 1 (7 ^ 1) = 8 := by
    rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num
  have hq_3 : σ 1 7 = 8 := by simpa using hs_3
  have hacc_3 : σ 1 5040 = 19344 := by
    rw [show (5040 : ℕ) = 720 * 7 by norm_num,
      (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
      hacc_2, hq_3]
    norm_num
  have hs_4 : σ 1 (11 ^ 1) = 12 := by
    rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num
  have hq_4 : σ 1 11 = 12 := by simpa using hs_4
  have hacc_4 : σ 1 55440 = 232128 := by
    rw [show (55440 : ℕ) = 5040 * 11 by norm_num,
      (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
      hacc_3, hq_4]
    norm_num
  exact hacc_4

private lemma explicit_cert_360 : (σ 1 360 * 55440) ^ 28 * 55440 < (232128 * 360) ^ 28 * 360 := by
  have hs : σ 1 360 = 1170 := by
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
    have hs_2 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_2 : σ 1 5 = 6 := by simpa using hs_2
    have hacc_2 : σ 1 360 = 1170 := by
      rw [show (360 : ℕ) = 72 * 5 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

private lemma explicit_cert_720 : (σ 1 720 * 55440) ^ 28 * 55440 < (232128 * 720) ^ 28 * 720 := by
  have hs : σ 1 720 = 2418 := by
    have hs_0 : σ 1 (2 ^ 4) = 31 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 16 = 31 := by simpa using hs_0
    have hacc_0 : σ 1 16 = 31 := hq_0
    have hs_1 : σ 1 (3 ^ 2) = 13 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_1 : σ 1 9 = 13 := by simpa using hs_1
    have hacc_1 : σ 1 144 = 403 := by
      rw [show (144 : ℕ) = 16 * 9 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    have hs_2 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_2 : σ 1 5 = 6 := by simpa using hs_2
    have hacc_2 : σ 1 720 = 2418 := by
      rw [show (720 : ℕ) = 144 * 5 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

private lemma explicit_cert_840 : (σ 1 840 * 55440) ^ 28 * 55440 < (232128 * 840) ^ 28 * 840 := by
  have hs : σ 1 840 = 2880 := by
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
    have hs_2 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_2 : σ 1 5 = 6 := by simpa using hs_2
    have hacc_2 : σ 1 120 = 360 := by
      rw [show (120 : ℕ) = 24 * 5 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    have hs_3 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_3 : σ 1 7 = 8 := by simpa using hs_3
    have hacc_3 : σ 1 840 = 2880 := by
      rw [show (840 : ℕ) = 120 * 7 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_2, hq_3]
      norm_num
    exact hacc_3
  rw [hs]
  norm_num

private lemma explicit_cert_1260 : (σ 1 1260 * 55440) ^ 28 * 55440 < (232128 * 1260) ^ 28 * 1260 := by
  have hs : σ 1 1260 = 4368 := by
    have hs_0 : σ 1 (2 ^ 2) = 7 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 4 = 7 := by simpa using hs_0
    have hacc_0 : σ 1 4 = 7 := hq_0
    have hs_1 : σ 1 (3 ^ 2) = 13 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_1 : σ 1 9 = 13 := by simpa using hs_1
    have hacc_1 : σ 1 36 = 91 := by
      rw [show (36 : ℕ) = 4 * 9 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    have hs_2 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_2 : σ 1 5 = 6 := by simpa using hs_2
    have hacc_2 : σ 1 180 = 546 := by
      rw [show (180 : ℕ) = 36 * 5 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    have hs_3 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_3 : σ 1 7 = 8 := by simpa using hs_3
    have hacc_3 : σ 1 1260 = 4368 := by
      rw [show (1260 : ℕ) = 180 * 7 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_2, hq_3]
      norm_num
    exact hacc_3
  rw [hs]
  norm_num

private lemma explicit_cert_1440 : (σ 1 1440 * 55440) ^ 28 * 55440 < (232128 * 1440) ^ 28 * 1440 := by
  have hs : σ 1 1440 = 4914 := by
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
    have hs_2 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_2 : σ 1 5 = 6 := by simpa using hs_2
    have hacc_2 : σ 1 1440 = 4914 := by
      rw [show (1440 : ℕ) = 288 * 5 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

private lemma explicit_cert_1680 : (σ 1 1680 * 55440) ^ 28 * 55440 < (232128 * 1680) ^ 28 * 1680 := by
  have hs : σ 1 1680 = 5952 := by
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
    have hs_3 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_3 : σ 1 7 = 8 := by simpa using hs_3
    have hacc_3 : σ 1 1680 = 5952 := by
      rw [show (1680 : ℕ) = 240 * 7 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_2, hq_3]
      norm_num
    exact hacc_3
  rw [hs]
  norm_num

private lemma explicit_cert_2160 : (σ 1 2160 * 55440) ^ 28 * 55440 < (232128 * 2160) ^ 28 * 2160 := by
  have hs : σ 1 2160 = 7440 := by
    have hs_0 : σ 1 (2 ^ 4) = 31 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 16 = 31 := by simpa using hs_0
    have hacc_0 : σ 1 16 = 31 := hq_0
    have hs_1 : σ 1 (3 ^ 3) = 40 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_1 : σ 1 27 = 40 := by simpa using hs_1
    have hacc_1 : σ 1 432 = 1240 := by
      rw [show (432 : ℕ) = 16 * 27 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    have hs_2 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_2 : σ 1 5 = 6 := by simpa using hs_2
    have hacc_2 : σ 1 2160 = 7440 := by
      rw [show (2160 : ℕ) = 432 * 5 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

private lemma explicit_cert_2520 : (σ 1 2520 * 55440) ^ 28 * 55440 < (232128 * 2520) ^ 28 * 2520 := by
  have hs : σ 1 2520 = 9360 := by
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
    have hs_2 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_2 : σ 1 5 = 6 := by simpa using hs_2
    have hacc_2 : σ 1 360 = 1170 := by
      rw [show (360 : ℕ) = 72 * 5 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    have hs_3 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_3 : σ 1 7 = 8 := by simpa using hs_3
    have hacc_3 : σ 1 2520 = 9360 := by
      rw [show (2520 : ℕ) = 360 * 7 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_2, hq_3]
      norm_num
    exact hacc_3
  rw [hs]
  norm_num

private lemma explicit_cert_3360 : (σ 1 3360 * 55440) ^ 28 * 55440 < (232128 * 3360) ^ 28 * 3360 := by
  have hs : σ 1 3360 = 12096 := by
    have hs_0 : σ 1 (2 ^ 5) = 63 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 32 = 63 := by simpa using hs_0
    have hacc_0 : σ 1 32 = 63 := hq_0
    have hs_1 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_1 : σ 1 3 = 4 := by simpa using hs_1
    have hacc_1 : σ 1 96 = 252 := by
      rw [show (96 : ℕ) = 32 * 3 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    have hs_2 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_2 : σ 1 5 = 6 := by simpa using hs_2
    have hacc_2 : σ 1 480 = 1512 := by
      rw [show (480 : ℕ) = 96 * 5 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    have hs_3 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_3 : σ 1 7 = 8 := by simpa using hs_3
    have hacc_3 : σ 1 3360 = 12096 := by
      rw [show (3360 : ℕ) = 480 * 7 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_2, hq_3]
      norm_num
    exact hacc_3
  rw [hs]
  norm_num

private lemma explicit_cert_3780 : (σ 1 3780 * 55440) ^ 28 * 55440 < (232128 * 3780) ^ 28 * 3780 := by
  have hs : σ 1 3780 = 13440 := by
    have hs_0 : σ 1 (2 ^ 2) = 7 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 4 = 7 := by simpa using hs_0
    have hacc_0 : σ 1 4 = 7 := hq_0
    have hs_1 : σ 1 (3 ^ 3) = 40 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_1 : σ 1 27 = 40 := by simpa using hs_1
    have hacc_1 : σ 1 108 = 280 := by
      rw [show (108 : ℕ) = 4 * 27 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    have hs_2 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_2 : σ 1 5 = 6 := by simpa using hs_2
    have hacc_2 : σ 1 540 = 1680 := by
      rw [show (540 : ℕ) = 108 * 5 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    have hs_3 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_3 : σ 1 7 = 8 := by simpa using hs_3
    have hacc_3 : σ 1 3780 = 13440 := by
      rw [show (3780 : ℕ) = 540 * 7 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_2, hq_3]
      norm_num
    exact hacc_3
  rw [hs]
  norm_num

private lemma explicit_cert_3960 : (σ 1 3960 * 55440) ^ 28 * 55440 < (232128 * 3960) ^ 28 * 3960 := by
  have hs : σ 1 3960 = 14040 := by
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
    have hs_2 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_2 : σ 1 5 = 6 := by simpa using hs_2
    have hacc_2 : σ 1 360 = 1170 := by
      rw [show (360 : ℕ) = 72 * 5 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    have hs_3 : σ 1 (11 ^ 1) = 12 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 11)]
      norm_num
    have hq_3 : σ 1 11 = 12 := by simpa using hs_3
    have hacc_3 : σ 1 3960 = 14040 := by
      rw [show (3960 : ℕ) = 360 * 11 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_2, hq_3]
      norm_num
    exact hacc_3
  rw [hs]
  norm_num

private lemma explicit_cert_4320 : (σ 1 4320 * 55440) ^ 28 * 55440 < (232128 * 4320) ^ 28 * 4320 := by
  have hs : σ 1 4320 = 15120 := by
    have hs_0 : σ 1 (2 ^ 5) = 63 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 32 = 63 := by simpa using hs_0
    have hacc_0 : σ 1 32 = 63 := hq_0
    have hs_1 : σ 1 (3 ^ 3) = 40 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_1 : σ 1 27 = 40 := by simpa using hs_1
    have hacc_1 : σ 1 864 = 2520 := by
      rw [show (864 : ℕ) = 32 * 27 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    have hs_2 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_2 : σ 1 5 = 6 := by simpa using hs_2
    have hacc_2 : σ 1 4320 = 15120 := by
      rw [show (4320 : ℕ) = 864 * 5 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

private lemma explicit_cert_4680 : (σ 1 4680 * 55440) ^ 28 * 55440 < (232128 * 4680) ^ 28 * 4680 := by
  have hs : σ 1 4680 = 16380 := by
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
    have hs_2 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_2 : σ 1 5 = 6 := by simpa using hs_2
    have hacc_2 : σ 1 360 = 1170 := by
      rw [show (360 : ℕ) = 72 * 5 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    have hs_3 : σ 1 (13 ^ 1) = 14 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 13)]
      norm_num
    have hq_3 : σ 1 13 = 14 := by simpa using hs_3
    have hacc_3 : σ 1 4680 = 16380 := by
      rw [show (4680 : ℕ) = 360 * 13 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_2, hq_3]
      norm_num
    exact hacc_3
  rw [hs]
  norm_num

private lemma explicit_cert_5040 : (σ 1 5040 * 55440) ^ 28 * 55440 < (232128 * 5040) ^ 28 * 5040 := by
  have hs : σ 1 5040 = 19344 := by
    have hs_0 : σ 1 (2 ^ 4) = 31 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 16 = 31 := by simpa using hs_0
    have hacc_0 : σ 1 16 = 31 := hq_0
    have hs_1 : σ 1 (3 ^ 2) = 13 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_1 : σ 1 9 = 13 := by simpa using hs_1
    have hacc_1 : σ 1 144 = 403 := by
      rw [show (144 : ℕ) = 16 * 9 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    have hs_2 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_2 : σ 1 5 = 6 := by simpa using hs_2
    have hacc_2 : σ 1 720 = 2418 := by
      rw [show (720 : ℕ) = 144 * 5 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    have hs_3 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_3 : σ 1 7 = 8 := by simpa using hs_3
    have hacc_3 : σ 1 5040 = 19344 := by
      rw [show (5040 : ℕ) = 720 * 7 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_2, hq_3]
      norm_num
    exact hacc_3
  rw [hs]
  norm_num

private def b2 (n : ℕ) : ℕ :=
  if 16 ∣ n then 16 else if 8 ∣ n then 8 else if 4 ∣ n then 4 else if 2 ∣ n then 2 else 1

private def b3 (n : ℕ) : ℕ :=
  if 9 ∣ n then 9 else if 3 ∣ n then 3 else 1

private def b5 (n : ℕ) : ℕ := if 5 ∣ n then 5 else 1

private def b7 (n : ℕ) : ℕ := if 7 ∣ n then 7 else 1

private noncomputable def f2 (n : ℕ) : ℝ :=
  if 16 ∣ n then 2 else if 8 ∣ n then 15 / 8 else if 4 ∣ n then 7 / 4 else if 2 ∣ n then 3 / 2 else 1

private noncomputable def f3 (n : ℕ) : ℝ :=
  if 9 ∣ n then 3 / 2 else if 3 ∣ n then 4 / 3 else 1

private noncomputable def f5 (n : ℕ) : ℝ := if 5 ∣ n then 5 / 4 else 1

private noncomputable def f7 (n : ℕ) : ℝ := if 7 ∣ n then 7 / 6 else 1

private def S11 (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun p => 11 ≤ p)

private lemma b_dvd_and_coprime (n : ℕ) :
    (b2 n * b3 n * b5 n * b7 n) ∣ n ∧ (b2 n * b3 n * b5 n * b7 n) ∣ 5040 := by
  have h2 : b2 n ∣ n ∧ b2 n ∣ 16 := by
    dsimp [b2]; split_ifs with c16 c8 c4 c2
    · exact ⟨c16, by decide⟩
    · exact ⟨c8, by decide⟩
    · exact ⟨c4, by decide⟩
    · exact ⟨c2, by decide⟩
    · exact ⟨one_dvd n, by decide⟩
  have h3 : b3 n ∣ n ∧ b3 n ∣ 9 := by
    dsimp [b3]; split_ifs with c9 c3
    · exact ⟨c9, by decide⟩
    · exact ⟨c3, by decide⟩
    · exact ⟨one_dvd n, by decide⟩
  have h5 : b5 n ∣ n ∧ b5 n ∣ 5 := by
    dsimp [b5]; split_ifs with c5
    · exact ⟨c5, by decide⟩
    · exact ⟨one_dvd n, by decide⟩
  have h7 : b7 n ∣ n ∧ b7 n ∣ 7 := by
    dsimp [b7]; split_ifs with c7
    · exact ⟨c7, by decide⟩
    · exact ⟨one_dvd n, by decide⟩
  have c23 : Nat.Coprime (b2 n) (b3 n) :=
    (by decide : Nat.Coprime 16 9).coprime_dvd_left h2.2 |>.coprime_dvd_right h3.2
  have d23 : b2 n * b3 n ∣ n := c23.mul_dvd_of_dvd_of_dvd h2.1 h3.1
  have d23_144 : b2 n * b3 n ∣ 144 := Nat.mul_dvd_mul h2.2 h3.2
  have c235 : Nat.Coprime (b2 n * b3 n) (b5 n) :=
    (by decide : Nat.Coprime 144 5).coprime_dvd_left d23_144 |>.coprime_dvd_right h5.2
  have d235 : b2 n * b3 n * b5 n ∣ n := c235.mul_dvd_of_dvd_of_dvd d23 h5.1
  have d235_720 : b2 n * b3 n * b5 n ∣ 720 := Nat.mul_dvd_mul d23_144 h5.2
  have c2357 : Nat.Coprime (b2 n * b3 n * b5 n) (b7 n) :=
    (by decide : Nat.Coprime 720 7).coprime_dvd_left d235_720 |>.coprime_dvd_right h7.2
  exact ⟨c2357.mul_dvd_of_dvd_of_dvd d235 h7.1, Nat.mul_dvd_mul d235_720 h7.2⟩

private lemma not_dvd_5040_of_prime_ge_11 {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) : ¬ p ∣ 5040 := by
  intro hd
  rw [show (5040 : ℕ) = 2 ^ 4 * (3 ^ 2 * (5 * 7)) by norm_num] at hd
  rcases hp.dvd_mul.mp hd with h16 | hrest
  · have h := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h16); omega
  · rcases hp.dvd_mul.mp hrest with h9 | h35
    · have h := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h9); omega
    · rcases hp.dvd_mul.mp h35 with h5 | h7
      · have h := Nat.le_of_dvd (by decide) h5; omega
      · have h := Nat.le_of_dvd (by decide) h7; omega

private lemma base_mul_eleven_pow_le {n : ℕ} (hn : n ≠ 0) :
    (b2 n * b3 n * b5 n * b7 n) ∣ n ∧
      b2 n * b3 n * b5 n * b7 n * 11 ^ (S11 n).card ≤ n := by
  obtain ⟨hdB, hd5040⟩ := b_dvd_and_coprime n
  refine ⟨hdB, ?_⟩
  let P11 : ℕ := ∏ p ∈ S11 n, p
  have hP11_dvd : P11 ∣ n := by
    have hsub : S11 n ⊆ n.primeFactors := filter_subset _ _
    exact dvd_trans (Finset.prod_dvd_prod_of_subset (S11 n) n.primeFactors id hsub) (Nat.prod_primeFactors_dvd n)
  have hcop : Nat.Coprime (b2 n * b3 n * b5 n * b7 n) P11 := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have hp11 : 11 ≤ p := (mem_filter.mp hp).2
    have hnd := not_dvd_5040_of_prime_ge_11 hp_pr hp11
    exact (hp_pr.coprime_iff_not_dvd.mpr hnd).symm.coprime_dvd_left hd5040
  have hmul_dvd : b2 n * b3 n * b5 n * b7 n * P11 ∣ n :=
    hcop.mul_dvd_of_dvd_of_dvd hdB hP11_dvd
  have hpow_le : 11 ^ (S11 n).card ≤ P11 := by
    dsimp [P11]
    calc
      11 ^ (S11 n).card = ∏ _p ∈ S11 n, 11 := by simp
      _ ≤ ∏ p ∈ S11 n, p := Finset.prod_le_prod' fun p hp => (mem_filter.mp hp).2
  calc
    b2 n * b3 n * b5 n * b7 n * 11 ^ (S11 n).card
      ≤ b2 n * b3 n * b5 n * b7 n * P11 := Nat.mul_le_mul_left _ hpow_le
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hmul_dvd

private lemma geom_le_ratio {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ i ∈ range (k + 1), (p : ℝ) ^ i) ≤ (p : ℝ) ^ k * ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  rw [← mul_div_assoc, le_div_iff₀ (by linarith), geom_sum_mul, pow_succ]
  linarith

private lemma prime_lt_eleven_cases : ∀ q < 11, q.Prime → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
  decide

private lemma prime_lt_eleven_mem : ∀ q < 11, q.Prime → q ∈ ({2, 3, 5, 7} : Finset ℕ) := by
  decide

private lemma prime_factor_envelope {n p : ℕ} (hn0 : n ≠ 0) (hp_mem : p ∈ n.primeFactors) :
    let k := n.factorization p
    let g := if p = 2 then f2 n else if p = 3 then f3 n else if p = 5 then f5 n else if p = 7 then f7 n else (11 / 10 : ℝ)
    (∑ i ∈ range (k + 1), (p : ℝ) ^ i) ≤ (p : ℝ) ^ k * g := by
  dsimp only
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
  set k := n.factorization p
  have hk1 : 1 ≤ k := hp.dvd_iff_one_le_factorization hn0 |>.mp hpn
  by_cases h2 : p = 2
  · subst h2
    simp only [↓reduceIte]
    have hd2 : 2 ∣ n := hpn
    by_cases hk_eq1 : k = 1
    · have hnd4 : ¬ 4 ∣ n := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, hp.pow_dvd_iff_le_factorization hn0]
        omega
      have hnd8 : ¬ 8 ∣ n := fun h => hnd4 (dvd_trans (by decide) h)
      have hnd16 : ¬ 16 ∣ n := fun h => hnd8 (dvd_trans (by decide) h)
      simp only [f2, hnd16, hnd8, hnd4, hd2, ↓reduceIte, hk_eq1]
      norm_num [Finset.sum_range_succ]
    · by_cases hk_eq2 : k = 2
      · have hd4 : 4 ∣ n := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, hp.pow_dvd_iff_le_factorization hn0]; omega
        have hnd8 : ¬ 8 ∣ n := by
          rw [show (8 : ℕ) = 2 ^ 3 by norm_num, hp.pow_dvd_iff_le_factorization hn0]; omega
        have hnd16 : ¬ 16 ∣ n := fun h => hnd8 (dvd_trans (by decide) h)
        simp only [f2, hnd16, hnd8, hd4, ↓reduceIte, hk_eq2]
        norm_num [Finset.sum_range_succ]
      · by_cases hk_eq3 : k = 3
        · have hd8 : 8 ∣ n := by
            rw [show (8 : ℕ) = 2 ^ 3 by norm_num, hp.pow_dvd_iff_le_factorization hn0]; omega
          have hnd16 : ¬ 16 ∣ n := by
            rw [show (16 : ℕ) = 2 ^ 4 by norm_num, hp.pow_dvd_iff_le_factorization hn0]; omega
          simp only [f2, hnd16, hd8, ↓reduceIte, hk_eq3]
          norm_num [Finset.sum_range_succ]
        · have hd16 : 16 ∣ n := by
            rw [show (16 : ℕ) = 2 ^ 4 by norm_num, hp.pow_dvd_iff_le_factorization hn0]; omega
          simp only [f2, hd16, ↓reduceIte]
          have hg := geom_le_ratio hp k
          norm_num at hg
          exact hg
  · by_cases h3 : p = 3
    · subst h3
      simp only [h2, ↓reduceIte]
      have hd3 : 3 ∣ n := hpn
      by_cases hk_eq1 : k = 1
      · have hnd9 : ¬ 9 ∣ n := by
          rw [show (9 : ℕ) = 3 ^ 2 by norm_num, hp.pow_dvd_iff_le_factorization hn0]; omega
        simp only [f3, hnd9, hd3, ↓reduceIte, hk_eq1]
        norm_num [Finset.sum_range_succ]
      · have hd9 : 9 ∣ n := by
          rw [show (9 : ℕ) = 3 ^ 2 by norm_num, hp.pow_dvd_iff_le_factorization hn0]; omega
        simp only [f3, hd9, ↓reduceIte]
        have hg := geom_le_ratio hp k
        norm_num at hg
        exact hg
    · by_cases h5 : p = 5
      · subst h5
        simp only [h2, h3, ↓reduceIte, f5, hpn]
        have hg := geom_le_ratio hp k
        norm_num at hg
        exact hg
      · by_cases h7 : p = 7
        · subst h7
          simp only [h2, h3, h5, ↓reduceIte, f7, hpn]
          have hg := geom_le_ratio hp k
          norm_num at hg
          exact hg
        · simp only [h2, h3, h5, h7, ↓reduceIte]
          have hp11 : 11 ≤ p := by
            by_contra hlt
            rcases prime_lt_eleven_cases p (Nat.lt_of_not_ge hlt) hp with rfl | rfl | rfl | rfl <;> contradiction
          have hpR : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp11
          have hrat : (p : ℝ) / ((p : ℝ) - 1) ≤ 11 / 10 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith
          exact (geom_le_ratio hp k).trans (mul_le_mul_of_nonneg_left hrat (by positivity))

private lemma sigma_le_envelope {n : ℕ} (hn : n ≠ 0) :
    (σ 1 n : ℝ) ≤ (n : ℝ) * f2 n * f3 n * f5 n * f7 n * (11 / 10 : ℝ) ^ (S11 n).card := by
  classical
  let g (p : ℕ) : ℝ :=
    if p = 2 then f2 n else if p = 3 then f3 n else if p = 5 then f5 n else if p = 7 then f7 n else (11 / 10 : ℝ)
  have hg_one : ∀ p : ℕ, 1 ≤ g p := by
    intro p
    dsimp [g, f2, f3, f5, f7]
    split_ifs <;> norm_num
  have hprod_n : (∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p)) = (n : ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  have hstep1 : (σ 1 n : ℝ) ≤ (n : ℝ) * (∏ p ∈ n.primeFactors, g p) := by
    calc
      (σ 1 n : ℝ) = ∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p + 1), (p : ℝ) ^ i := by
        simp only [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors hn, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow]
      _ ≤ ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p) * g p) :=
        Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp => prime_factor_envelope hn hp)
      _ = (n : ℝ) * (∏ p ∈ n.primeFactors, g p) := by
        rw [Finset.prod_mul_distrib, hprod_n]
  let S_sm : Finset ℕ := n.primeFactors.filter (fun p => ¬ 11 ≤ p)
  have hsplit : (∏ p ∈ n.primeFactors, g p) =
      (∏ p ∈ S_sm, g p) * (∏ p ∈ S11 n, g p) := by
    dsimp [S11, S_sm]
    rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]
  have hbig : (∏ p ∈ S11 n, g p) = (11 / 10 : ℝ) ^ (S11 n).card := by
    calc
      (∏ p ∈ S11 n, g p) = ∏ _p ∈ S11 n, (11 / 10 : ℝ) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp11 : 11 ≤ p := (mem_filter.mp hp).2
        have ne2 : p ≠ 2 := by omega
        have ne3 : p ≠ 3 := by omega
        have ne5 : p ≠ 5 := by omega
        have ne7 : p ≠ 7 := by omega
        simp [g, ne2, ne3, ne5, ne7]
      _ = (11 / 10 : ℝ) ^ (S11 n).card := by rw [Finset.prod_const]
  have hsub : S_sm ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have hlt : p < 11 := Nat.lt_of_not_ge (mem_filter.mp hp).2
    exact prime_lt_eleven_mem p hlt hpr
  have hsmall : (∏ p ∈ S_sm, g p) ≤ f2 n * f3 n * f5 n * f7 n := by
    have hsdiff := Finset.prod_sdiff hsub (f := g)
    have hrem : (1 : ℝ) ≤ ∏ p ∈ ({2, 3, 5, 7} : Finset ℕ) \ S_sm, g p :=
      Finset.one_le_prod fun p _ => hg_one p
    have hsm_nn : 0 ≤ ∏ p ∈ S_sm, g p :=
      Finset.prod_nonneg fun p _ => le_trans (by norm_num) (hg_one p)
    calc
      (∏ p ∈ S_sm, g p)
        ≤ (∏ p ∈ ({2, 3, 5, 7} : Finset ℕ) \ S_sm, g p) * (∏ p ∈ S_sm, g p) :=
          le_mul_of_one_le_left hsm_nn hrem
      _ = ∏ p ∈ ({2, 3, 5, 7} : Finset ℕ), g p := hsdiff
      _ = f2 n * f3 n * f5 n * f7 n := by norm_num [g]; ring
  have hprod_le : (∏ p ∈ n.primeFactors, g p) ≤
      f2 n * f3 n * f5 n * f7 n * (11 / 10 : ℝ) ^ (S11 n).card := by
    rw [hsplit, hbig]
    exact mul_le_mul_of_nonneg_right hsmall (by positivity)
  calc
    (σ 1 n : ℝ) ≤ (n : ℝ) * (∏ p ∈ n.primeFactors, g p) := hstep1
    _ ≤ (n : ℝ) * (f2 n * f3 n * f5 n * f7 n * (11 / 10 : ℝ) ^ (S11 n).card) :=
      mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = (n : ℝ) * f2 n * f3 n * f5 n * f7 n * (11 / 10 : ℝ) ^ (S11 n).card := by ring

private lemma close_from_linear_bound {n p q m : ℕ} (hn0 : n ≠ 0)
    (hm : m ≤ n)
    (hthr : (p * 55440) ^ 28 * 55440 < (q * 232128) ^ 28 * m)
    (h_lin : (q : ℝ) * (σ 1 n : ℝ) ≤ (p : ℝ) * (n : ℝ)) :
    (σ 1 n * 55440) ^ 28 * 55440 < (232128 * n) ^ 28 * n := by
  have hlin_nat : q * σ 1 n ≤ p * n := by exact_mod_cast h_lin
  have hmul1 : q * σ 1 n * 55440 ≤ p * n * 55440 := Nat.mul_le_mul_right 55440 hlin_nat
  have hpow : (q * σ 1 n * 55440) ^ 28 ≤ (p * n * 55440) ^ 28 := Nat.pow_le_pow_left hmul1 28
  have hn_pos : 0 < n ^ 28 := pow_pos (Nat.pos_of_ne_zero hn0) 28
  have hstep : q ^ 28 * ((σ 1 n * 55440) ^ 28 * 55440) < q ^ 28 * ((232128 * n) ^ 28 * n) := by
    calc
      q ^ 28 * ((σ 1 n * 55440) ^ 28 * 55440)
        = (q * σ 1 n * 55440) ^ 28 * 55440 := by ring
      _ ≤ (p * n * 55440) ^ 28 * 55440 := Nat.mul_le_mul_right 55440 hpow
      _ = ((p * 55440) ^ 28 * 55440) * n ^ 28 := by ring
      _ < ((q * 232128) ^ 28 * m) * n ^ 28 := Nat.mul_lt_mul_of_pos_right hthr hn_pos
      _ ≤ ((q * 232128) ^ 28 * n) * n ^ 28 :=
          Nat.mul_le_mul_right (n ^ 28) (Nat.mul_le_mul_left _ hm)
      _ = q ^ 28 * ((232128 * n) ^ 28 * n) := by ring
  exact Nat.lt_of_mul_lt_mul_left hstep


set_option maxHeartbeats 2000000 in
private lemma cert_branch_d2_16 {n r : ℕ} (hn0 : n ≠ 0) (hn5040 : n ≤ 5040) (hr4 : r < 4)
    (hdvd : 16 * b3 n * b5 n * b7 n ∣ n)
    (hB : 16 * b3 n * b5 n * b7 n * 11 ^ r ≤ n)
    (h_env : (σ 1 n : ℝ) ≤ (n : ℝ) * (2) * f3 n * f5 n * f7 n * (11 / 10 : ℝ) ^ r) :
    (σ 1 n * 55440) ^ 28 * 55440 < (232128 * n) ^ 28 * n := by
  by_cases hd9 : 9 ∣ n
  · simp only [b3, f3, hd9, ↓reduceIte] at hB hdvd h_env
    by_cases hd5 : 5 ∣ n
    · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
      by_cases hd7 : 7 ∣ n
      · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
        interval_cases r
        · by_cases hthr : 189622 ≤ n
          · exact close_from_linear_bound hn0 (p := 35) (q := 8) (m := 189622) hthr (by norm_num) (by norm_num at h_env ⊢; linarith)
          · have hmod : n % 5040 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
            have heq : n = 5040 := by omega
            subst heq; exact explicit_cert_5040
        · omega
        · omega
        · omega
      · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
        interval_cases r
        · by_cases hthr : 2532 ≤ n
          · exact close_from_linear_bound hn0 (p := 15) (q := 4) (m := 2532) hthr (by norm_num) (by norm_num at h_env ⊢; linarith)
          · have hmod : n % 720 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
            have hcases : n = 720 ∨ n = 1440 ∨ n = 2160 := by omega
            rcases hcases with rfl | rfl | rfl
            · exact explicit_cert_720
            · exact explicit_cert_1440
            · exact explicit_cert_2160
        · omega
        · omega
        · omega
    · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
      by_cases hd7 : 7 ∣ n
      · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
        interval_cases r
        · exact close_from_linear_bound hn0 (p := 7) (q := 2) (m := 1008) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · omega
        · omega
        · omega
      · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
        interval_cases r
        · exact close_from_linear_bound hn0 (p := 3) (q := 1) (m := 144) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · exact close_from_linear_bound hn0 (p := 33) (q := 10) (m := 1584) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · omega
        · omega
  · by_cases hd3 : 3 ∣ n
    · simp only [b3, f3, hd9, hd3, ↓reduceIte] at hB hdvd h_env
      by_cases hd5 : 5 ∣ n
      · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
        by_cases hd7 : 7 ∣ n
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · by_cases hthr : 7009 ≤ n
            · exact close_from_linear_bound hn0 (p := 35) (q := 9) (m := 7009) hthr (by norm_num) (by norm_num at h_env ⊢; linarith)
            · have hmod : n % 1680 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
              have hcases : n = 1680 ∨ n = 3360 ∨ n = 5040 := by omega
              rcases hcases with rfl | rfl | rfl
              · exact explicit_cert_1680
              · exact explicit_cert_3360
              · exact explicit_cert_5040
          · omega
          · omega
          · omega
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 10) (q := 3) (m := 240) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 11) (q := 3) (m := 2640) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
          · omega
      · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
        by_cases hd7 : 7 ∣ n
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 28) (q := 9) (m := 336) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 154) (q := 45) (m := 3696) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
          · omega
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 8) (q := 3) (m := 48) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 44) (q := 15) (m := 528) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
          · omega
    · simp only [b3, f3, hd9, hd3, ↓reduceIte] at hB hdvd h_env
      by_cases hd5 : 5 ∣ n
      · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
        by_cases hd7 : 7 ∣ n
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 35) (q := 12) (m := 560) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
          · omega
          · omega
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 5) (q := 2) (m := 80) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 11) (q := 4) (m := 880) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
          · omega
      · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
        by_cases hd7 : 7 ∣ n
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 7) (q := 3) (m := 112) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 77) (q := 30) (m := 1232) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
          · omega
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 2) (q := 1) (m := 16) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 11) (q := 5) (m := 176) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 121) (q := 50) (m := 1936) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega

set_option maxHeartbeats 2000000 in
private lemma cert_branch_d2_8 {n r : ℕ} (hn0 : n ≠ 0) (hn5040 : n ≤ 5040) (hr4 : r < 4)
    (hdvd : 8 * b3 n * b5 n * b7 n ∣ n)
    (hB : 8 * b3 n * b5 n * b7 n * 11 ^ r ≤ n)
    (h_env : (σ 1 n : ℝ) ≤ (n : ℝ) * (15 / 8) * f3 n * f5 n * f7 n * (11 / 10 : ℝ) ^ r) :
    (σ 1 n * 55440) ^ 28 * 55440 < (232128 * n) ^ 28 * n := by
  by_cases hd9 : 9 ∣ n
  · simp only [b3, f3, hd9, ↓reduceIte] at hB hdvd h_env
    by_cases hd5 : 5 ∣ n
    · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
      by_cases hd7 : 7 ∣ n
      · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
        interval_cases r
        · by_cases hthr : 31124 ≤ n
          · exact close_from_linear_bound hn0 (p := 525) (q := 128) (m := 31124) hthr (by norm_num) (by norm_num at h_env ⊢; linarith)
          · have hmod : n % 2520 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
            have hcases : n = 2520 ∨ n = 5040 := by omega
            rcases hcases with rfl | rfl
            · exact explicit_cert_2520
            · exact explicit_cert_5040
        · omega
        · omega
        · omega
      · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
        interval_cases r
        · by_cases hthr : 416 ≤ n
          · exact close_from_linear_bound hn0 (p := 225) (q := 64) (m := 416) hthr (by norm_num) (by norm_num at h_env ⊢; linarith)
          · have hmod : n % 360 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
            have heq : n = 360 := by omega
            subst heq; exact explicit_cert_360
        · by_cases hthr : 5992 ≤ n
          · exact close_from_linear_bound hn0 (p := 495) (q := 128) (m := 5992) hthr (by norm_num) (by norm_num at h_env ⊢; linarith)
          · have hmod : n % 360 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
            have hcases : n = 3960 ∨ n = 4320 ∨ n = 4680 ∨ n = 5040 := by omega
            rcases hcases with rfl | rfl | rfl | rfl
            · exact explicit_cert_3960
            · exact explicit_cert_4320
            · exact explicit_cert_4680
            · exact explicit_cert_5040
        · omega
        · omega
    · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
      by_cases hd7 : 7 ∣ n
      · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
        interval_cases r
        · exact close_from_linear_bound hn0 (p := 105) (q := 32) (m := 504) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · omega
        · omega
        · omega
      · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
        interval_cases r
        · exact close_from_linear_bound hn0 (p := 45) (q := 16) (m := 72) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · exact close_from_linear_bound hn0 (p := 99) (q := 32) (m := 792) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · omega
        · omega
  · by_cases hd3 : 3 ∣ n
    · simp only [b3, f3, hd9, hd3, ↓reduceIte] at hB hdvd h_env
      by_cases hd5 : 5 ∣ n
      · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
        by_cases hd7 : 7 ∣ n
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · by_cases hthr : 1151 ≤ n
            · exact close_from_linear_bound hn0 (p := 175) (q := 48) (m := 1151) hthr (by norm_num) (by norm_num at h_env ⊢; linarith)
            · have hmod : n % 840 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
              have heq : n = 840 := by omega
              subst heq; exact explicit_cert_840
          · omega
          · omega
          · omega
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 25) (q := 8) (m := 120) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 55) (q := 16) (m := 1320) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
          · omega
      · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
        by_cases hd7 : 7 ∣ n
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 35) (q := 12) (m := 168) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 77) (q := 24) (m := 1848) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
          · omega
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 5) (q := 2) (m := 24) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 11) (q := 4) (m := 264) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 121) (q := 40) (m := 2904) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
    · simp only [b3, f3, hd9, hd3, ↓reduceIte] at hB hdvd h_env
      by_cases hd5 : 5 ∣ n
      · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
        by_cases hd7 : 7 ∣ n
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 175) (q := 64) (m := 280) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 385) (q := 128) (m := 3080) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
          · omega
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 75) (q := 32) (m := 40) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 165) (q := 64) (m := 440) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 363) (q := 128) (m := 4840) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
      · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
        by_cases hd7 : 7 ∣ n
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 35) (q := 16) (m := 56) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 77) (q := 32) (m := 616) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
          · omega
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 15) (q := 8) (m := 8) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 33) (q := 16) (m := 88) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 363) (q := 160) (m := 968) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega

set_option maxHeartbeats 2000000 in
private lemma cert_branch_d2_4 {n r : ℕ} (hn0 : n ≠ 0) (hn5040 : n ≤ 5040) (hr4 : r < 4)
    (hdvd : 4 * b3 n * b5 n * b7 n ∣ n)
    (hB : 4 * b3 n * b5 n * b7 n * 11 ^ r ≤ n)
    (h_env : (σ 1 n : ℝ) ≤ (n : ℝ) * (7 / 4) * f3 n * f5 n * f7 n * (11 / 10 : ℝ) ^ r) :
    (σ 1 n * 55440) ^ 28 * 55440 < (232128 * n) ^ 28 * n := by
  by_cases hd9 : 9 ∣ n
  · simp only [b3, f3, hd9, ↓reduceIte] at hB hdvd h_env
    by_cases hd5 : 5 ∣ n
    · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
      by_cases hd7 : 7 ∣ n
      · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
        interval_cases r
        · by_cases hthr : 4510 ≤ n
          · exact close_from_linear_bound hn0 (p := 245) (q := 64) (m := 4510) hthr (by norm_num) (by norm_num at h_env ⊢; linarith)
          · have hmod : n % 1260 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
            have hcases : n = 1260 ∨ n = 2520 ∨ n = 3780 := by omega
            rcases hcases with rfl | rfl | rfl
            · exact explicit_cert_1260
            · exact explicit_cert_2520
            · exact explicit_cert_3780
        · omega
        · omega
        · omega
      · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
        interval_cases r
        · exact close_from_linear_bound hn0 (p := 105) (q := 32) (m := 180) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · exact close_from_linear_bound hn0 (p := 231) (q := 64) (m := 1980) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · omega
        · omega
    · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
      by_cases hd7 : 7 ∣ n
      · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
        interval_cases r
        · exact close_from_linear_bound hn0 (p := 49) (q := 16) (m := 252) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · exact close_from_linear_bound hn0 (p := 539) (q := 160) (m := 2772) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · omega
        · omega
      · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
        interval_cases r
        · exact close_from_linear_bound hn0 (p := 21) (q := 8) (m := 36) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · exact close_from_linear_bound hn0 (p := 231) (q := 80) (m := 396) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · exact close_from_linear_bound hn0 (p := 2541) (q := 800) (m := 4356) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · omega
  · by_cases hd3 : 3 ∣ n
    · simp only [b3, f3, hd9, hd3, ↓reduceIte] at hB hdvd h_env
      by_cases hd5 : 5 ∣ n
      · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
        by_cases hd7 : 7 ∣ n
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 245) (q := 72) (m := 420) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 539) (q := 144) (m := 4620) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
          · omega
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 35) (q := 12) (m := 60) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 77) (q := 24) (m := 660) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
          · omega
      · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
        by_cases hd7 : 7 ∣ n
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 49) (q := 18) (m := 84) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 539) (q := 180) (m := 924) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
          · omega
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 7) (q := 3) (m := 12) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 77) (q := 30) (m := 132) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 847) (q := 300) (m := 1452) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
    · simp only [b3, f3, hd9, hd3, ↓reduceIte] at hB hdvd h_env
      by_cases hd5 : 5 ∣ n
      · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
        by_cases hd7 : 7 ∣ n
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 245) (q := 96) (m := 140) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 539) (q := 192) (m := 1540) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
          · omega
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 35) (q := 16) (m := 20) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 77) (q := 32) (m := 220) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 847) (q := 320) (m := 2420) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
      · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
        by_cases hd7 : 7 ∣ n
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 49) (q := 24) (m := 28) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 539) (q := 240) (m := 308) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 5929) (q := 2400) (m := 3388) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 7) (q := 4) (m := 4) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 77) (q := 40) (m := 44) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 847) (q := 400) (m := 484) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega

set_option maxHeartbeats 2000000 in
private lemma cert_branch_d2_2 {n r : ℕ} (hn0 : n ≠ 0) (hn5040 : n ≤ 5040) (hr4 : r < 4)
    (hdvd : 2 * b3 n * b5 n * b7 n ∣ n)
    (hB : 2 * b3 n * b5 n * b7 n * 11 ^ r ≤ n)
    (h_env : (σ 1 n : ℝ) ≤ (n : ℝ) * (3 / 2) * f3 n * f5 n * f7 n * (11 / 10 : ℝ) ^ r) :
    (σ 1 n * 55440) ^ 28 * 55440 < (232128 * n) ^ 28 * n := by
  by_cases hd9 : 9 ∣ n
  · simp only [b3, f3, hd9, ↓reduceIte] at hB hdvd h_env
    by_cases hd5 : 5 ∣ n
    · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
      by_cases hd7 : 7 ∣ n
      · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
        interval_cases r
        · exact close_from_linear_bound hn0 (p := 105) (q := 32) (m := 630) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · omega
        · omega
        · omega
      · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
        interval_cases r
        · exact close_from_linear_bound hn0 (p := 45) (q := 16) (m := 90) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · exact close_from_linear_bound hn0 (p := 99) (q := 32) (m := 990) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · omega
        · omega
    · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
      by_cases hd7 : 7 ∣ n
      · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
        interval_cases r
        · exact close_from_linear_bound hn0 (p := 21) (q := 8) (m := 126) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · exact close_from_linear_bound hn0 (p := 231) (q := 80) (m := 1386) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · omega
        · omega
      · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
        interval_cases r
        · exact close_from_linear_bound hn0 (p := 9) (q := 4) (m := 18) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · exact close_from_linear_bound hn0 (p := 99) (q := 40) (m := 198) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · exact close_from_linear_bound hn0 (p := 1089) (q := 400) (m := 2178) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · omega
  · by_cases hd3 : 3 ∣ n
    · simp only [b3, f3, hd9, hd3, ↓reduceIte] at hB hdvd h_env
      by_cases hd5 : 5 ∣ n
      · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
        by_cases hd7 : 7 ∣ n
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 35) (q := 12) (m := 210) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 77) (q := 24) (m := 2310) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
          · omega
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 5) (q := 2) (m := 30) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 11) (q := 4) (m := 330) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 121) (q := 40) (m := 3630) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
      · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
        by_cases hd7 : 7 ∣ n
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 7) (q := 3) (m := 42) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 77) (q := 30) (m := 462) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
          · omega
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 2) (q := 1) (m := 6) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 11) (q := 5) (m := 66) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 121) (q := 50) (m := 726) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
    · simp only [b3, f3, hd9, hd3, ↓reduceIte] at hB hdvd h_env
      by_cases hd5 : 5 ∣ n
      · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
        by_cases hd7 : 7 ∣ n
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 35) (q := 16) (m := 70) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 77) (q := 32) (m := 770) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
          · omega
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 15) (q := 8) (m := 10) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 33) (q := 16) (m := 110) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 363) (q := 160) (m := 1210) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
      · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
        by_cases hd7 : 7 ∣ n
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 7) (q := 4) (m := 14) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 77) (q := 40) (m := 154) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 847) (q := 400) (m := 1694) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 3) (q := 2) (m := 2) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 33) (q := 20) (m := 22) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 363) (q := 200) (m := 242) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 3993) (q := 2000) (m := 2662) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)

set_option maxHeartbeats 2000000 in
private lemma cert_branch_d2_1 {n r : ℕ} (hn0 : n ≠ 0) (hn5040 : n ≤ 5040) (hr4 : r < 4)
    (hdvd : 1 * b3 n * b5 n * b7 n ∣ n)
    (hB : 1 * b3 n * b5 n * b7 n * 11 ^ r ≤ n)
    (h_env : (σ 1 n : ℝ) ≤ (n : ℝ) * (1) * f3 n * f5 n * f7 n * (11 / 10 : ℝ) ^ r) :
    (σ 1 n * 55440) ^ 28 * 55440 < (232128 * n) ^ 28 * n := by
  by_cases hd9 : 9 ∣ n
  · simp only [b3, f3, hd9, ↓reduceIte] at hB hdvd h_env
    by_cases hd5 : 5 ∣ n
    · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
      by_cases hd7 : 7 ∣ n
      · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
        interval_cases r
        · exact close_from_linear_bound hn0 (p := 35) (q := 16) (m := 315) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · exact close_from_linear_bound hn0 (p := 77) (q := 32) (m := 3465) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · omega
        · omega
      · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
        interval_cases r
        · exact close_from_linear_bound hn0 (p := 15) (q := 8) (m := 45) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · exact close_from_linear_bound hn0 (p := 33) (q := 16) (m := 495) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · omega
        · omega
    · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
      by_cases hd7 : 7 ∣ n
      · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
        interval_cases r
        · exact close_from_linear_bound hn0 (p := 7) (q := 4) (m := 63) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · exact close_from_linear_bound hn0 (p := 77) (q := 40) (m := 693) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · omega
        · omega
      · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
        interval_cases r
        · exact close_from_linear_bound hn0 (p := 3) (q := 2) (m := 9) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · exact close_from_linear_bound hn0 (p := 33) (q := 20) (m := 99) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · exact close_from_linear_bound hn0 (p := 363) (q := 200) (m := 1089) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
        · omega
  · by_cases hd3 : 3 ∣ n
    · simp only [b3, f3, hd9, hd3, ↓reduceIte] at hB hdvd h_env
      by_cases hd5 : 5 ∣ n
      · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
        by_cases hd7 : 7 ∣ n
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 35) (q := 18) (m := 105) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 77) (q := 36) (m := 1155) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
          · omega
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 5) (q := 3) (m := 15) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 11) (q := 6) (m := 165) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 121) (q := 60) (m := 1815) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
      · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
        by_cases hd7 : 7 ∣ n
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 14) (q := 9) (m := 21) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 77) (q := 45) (m := 231) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 847) (q := 450) (m := 2541) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 4) (q := 3) (m := 3) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 22) (q := 15) (m := 33) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 121) (q := 75) (m := 363) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 1331) (q := 750) (m := 3993) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
    · simp only [b3, f3, hd9, hd3, ↓reduceIte] at hB hdvd h_env
      by_cases hd5 : 5 ∣ n
      · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
        by_cases hd7 : 7 ∣ n
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 35) (q := 24) (m := 35) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 77) (q := 48) (m := 385) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 847) (q := 480) (m := 4235) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 5) (q := 4) (m := 5) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 11) (q := 8) (m := 55) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 121) (q := 80) (m := 605) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
      · simp only [b5, f5, hd5, ↓reduceIte] at hB hdvd h_env
        by_cases hd7 : 7 ∣ n
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 7) (q := 6) (m := 7) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 77) (q := 60) (m := 77) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 847) (q := 600) (m := 847) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · omega
        · simp only [b7, f7, hd7, ↓reduceIte] at hB hdvd h_env
          interval_cases r
          · exact close_from_linear_bound hn0 (p := 1) (q := 1) (m := 1) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 11) (q := 10) (m := 11) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 121) (q := 100) (m := 121) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)
          · exact close_from_linear_bound hn0 (p := 1331) (q := 1000) (m := 1331) (by omega) (by norm_num) (by norm_num at h_env ⊢; linarith)

private theorem master_5040_cert :
    ∀ n : ℕ, n ≠ 0 → n ≤ 5040 → (σ 1 n * 55440) ^ 28 * 55440 < (σ 1 55440 * n) ^ 28 * n := by
  intro n hn0 hn5040
  rw [sigma_55440_eq]
  obtain ⟨hdvd, hB⟩ := base_mul_eleven_pow_le hn0
  have h_env := sigma_le_envelope hn0
  set r := (S11 n).card
  have hr4 : r < 4 := by
    by_contra hr_ge
    have h4 : 11 ^ 4 ≤ 11 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hb_pos : 1 ≤ b2 n * b3 n * b5 n * b7 n := by
      dsimp [b2, b3, b5, b7]; split_ifs <;> omega
    have hbig : 1 * 11 ^ 4 ≤ b2 n * b3 n * b5 n * b7 n * 11 ^ r := Nat.mul_le_mul hb_pos h4
    omega
  by_cases hd16 : 16 ∣ n
  · simp only [b2, f2, hd16, ↓reduceIte] at hB hdvd h_env
    exact cert_branch_d2_16 hn0 hn5040 hr4 hdvd hB h_env
  · by_cases hd8 : 8 ∣ n
    · simp only [b2, f2, hd16, hd8, ↓reduceIte] at hB hdvd h_env
      exact cert_branch_d2_8 hn0 hn5040 hr4 hdvd hB h_env
    · by_cases hd4 : 4 ∣ n
      · simp only [b2, f2, hd16, hd8, hd4, ↓reduceIte] at hB hdvd h_env
        exact cert_branch_d2_4 hn0 hn5040 hr4 hdvd hB h_env
      · by_cases hd2 : 2 ∣ n
        · simp only [b2, f2, hd16, hd8, hd4, hd2, ↓reduceIte] at hB hdvd h_env
          exact cert_branch_d2_2 hn0 hn5040 hr4 hdvd hB h_env
        · simp only [b2, f2, hd16, hd8, hd4, hd2, ↓reduceIte] at hB hdvd h_env
          exact cert_branch_d2_1 hn0 hn5040 hr4 hdvd hB h_env

theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1.H1 :=
  master_5040_cert
