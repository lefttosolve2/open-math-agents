import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Formal Proof of `RiemannHypothesis.lagarias_criterion_rhs.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`
-/

open scoped ArithmeticFunction.sigma

lemma robin_shell_n196 : (σ 1 196 * 55440) ^ 28 * 55440 < (232128 * 196) ^ 28 * 196 := by
  have hs : σ 1 196 = 399 := by
    have hs_0 : σ 1 (2 ^ 2) = 7 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 4 = 7 := by simpa using hs_0
    have hacc_0 : σ 1 4 = 7 := hq_0
    have hs_1 : σ 1 (7 ^ 2) = 57 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_1 : σ 1 49 = 57 := by simpa using hs_1
    have hacc_1 : σ 1 196 = 399 := by
      rw [show (196 : ℕ) = 4 * 49 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n197 : (σ 1 197 * 55440) ^ 28 * 55440 < (232128 * 197) ^ 28 * 197 := by
  have hs : σ 1 197 = 198 := by
    have hs_0 : σ 1 (197 ^ 1) = 198 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 197)]
      norm_num
    have hq_0 : σ 1 197 = 198 := by simpa using hs_0
    have hacc_0 : σ 1 197 = 198 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n198 : (σ 1 198 * 55440) ^ 28 * 55440 < (232128 * 198) ^ 28 * 198 := by
  have hs : σ 1 198 = 468 := by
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
    have hs_2 : σ 1 (11 ^ 1) = 12 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 11)]
      norm_num
    have hq_2 : σ 1 11 = 12 := by simpa using hs_2
    have hacc_2 : σ 1 198 = 468 := by
      rw [show (198 : ℕ) = 18 * 11 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n199 : (σ 1 199 * 55440) ^ 28 * 55440 < (232128 * 199) ^ 28 * 199 := by
  have hs : σ 1 199 = 200 := by
    have hs_0 : σ 1 (199 ^ 1) = 200 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 199)]
      norm_num
    have hq_0 : σ 1 199 = 200 := by simpa using hs_0
    have hacc_0 : σ 1 199 = 200 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n200 : (σ 1 200 * 55440) ^ 28 * 55440 < (232128 * 200) ^ 28 * 200 := by
  have hs : σ 1 200 = 465 := by
    have hs_0 : σ 1 (2 ^ 3) = 15 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 8 = 15 := by simpa using hs_0
    have hacc_0 : σ 1 8 = 15 := hq_0
    have hs_1 : σ 1 (5 ^ 2) = 31 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_1 : σ 1 25 = 31 := by simpa using hs_1
    have hacc_1 : σ 1 200 = 465 := by
      rw [show (200 : ℕ) = 8 * 25 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n201 : (σ 1 201 * 55440) ^ 28 * 55440 < (232128 * 201) ^ 28 * 201 := by
  have hs : σ 1 201 = 272 := by
    have hs_0 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 3 = 4 := by simpa using hs_0
    have hacc_0 : σ 1 3 = 4 := hq_0
    have hs_1 : σ 1 (67 ^ 1) = 68 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 67)]
      norm_num
    have hq_1 : σ 1 67 = 68 := by simpa using hs_1
    have hacc_1 : σ 1 201 = 272 := by
      rw [show (201 : ℕ) = 3 * 67 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n202 : (σ 1 202 * 55440) ^ 28 * 55440 < (232128 * 202) ^ 28 * 202 := by
  have hs : σ 1 202 = 306 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (101 ^ 1) = 102 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 101)]
      norm_num
    have hq_1 : σ 1 101 = 102 := by simpa using hs_1
    have hacc_1 : σ 1 202 = 306 := by
      rw [show (202 : ℕ) = 2 * 101 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n203 : (σ 1 203 * 55440) ^ 28 * 55440 < (232128 * 203) ^ 28 * 203 := by
  have hs : σ 1 203 = 240 := by
    have hs_0 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_0 : σ 1 7 = 8 := by simpa using hs_0
    have hacc_0 : σ 1 7 = 8 := hq_0
    have hs_1 : σ 1 (29 ^ 1) = 30 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 29)]
      norm_num
    have hq_1 : σ 1 29 = 30 := by simpa using hs_1
    have hacc_1 : σ 1 203 = 240 := by
      rw [show (203 : ℕ) = 7 * 29 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n204 : (σ 1 204 * 55440) ^ 28 * 55440 < (232128 * 204) ^ 28 * 204 := by
  have hs : σ 1 204 = 504 := by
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
    have hs_2 : σ 1 (17 ^ 1) = 18 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 17)]
      norm_num
    have hq_2 : σ 1 17 = 18 := by simpa using hs_2
    have hacc_2 : σ 1 204 = 504 := by
      rw [show (204 : ℕ) = 12 * 17 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n205 : (σ 1 205 * 55440) ^ 28 * 55440 < (232128 * 205) ^ 28 * 205 := by
  have hs : σ 1 205 = 252 := by
    have hs_0 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_0 : σ 1 5 = 6 := by simpa using hs_0
    have hacc_0 : σ 1 5 = 6 := hq_0
    have hs_1 : σ 1 (41 ^ 1) = 42 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 41)]
      norm_num
    have hq_1 : σ 1 41 = 42 := by simpa using hs_1
    have hacc_1 : σ 1 205 = 252 := by
      rw [show (205 : ℕ) = 5 * 41 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n206 : (σ 1 206 * 55440) ^ 28 * 55440 < (232128 * 206) ^ 28 * 206 := by
  have hs : σ 1 206 = 312 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (103 ^ 1) = 104 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 103)]
      norm_num
    have hq_1 : σ 1 103 = 104 := by simpa using hs_1
    have hacc_1 : σ 1 206 = 312 := by
      rw [show (206 : ℕ) = 2 * 103 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n207 : (σ 1 207 * 55440) ^ 28 * 55440 < (232128 * 207) ^ 28 * 207 := by
  have hs : σ 1 207 = 312 := by
    have hs_0 : σ 1 (3 ^ 2) = 13 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 9 = 13 := by simpa using hs_0
    have hacc_0 : σ 1 9 = 13 := hq_0
    have hs_1 : σ 1 (23 ^ 1) = 24 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 23)]
      norm_num
    have hq_1 : σ 1 23 = 24 := by simpa using hs_1
    have hacc_1 : σ 1 207 = 312 := by
      rw [show (207 : ℕ) = 9 * 23 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n208 : (σ 1 208 * 55440) ^ 28 * 55440 < (232128 * 208) ^ 28 * 208 := by
  have hs : σ 1 208 = 434 := by
    have hs_0 : σ 1 (2 ^ 4) = 31 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 16 = 31 := by simpa using hs_0
    have hacc_0 : σ 1 16 = 31 := hq_0
    have hs_1 : σ 1 (13 ^ 1) = 14 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 13)]
      norm_num
    have hq_1 : σ 1 13 = 14 := by simpa using hs_1
    have hacc_1 : σ 1 208 = 434 := by
      rw [show (208 : ℕ) = 16 * 13 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n209 : (σ 1 209 * 55440) ^ 28 * 55440 < (232128 * 209) ^ 28 * 209 := by
  have hs : σ 1 209 = 240 := by
    have hs_0 : σ 1 (11 ^ 1) = 12 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 11)]
      norm_num
    have hq_0 : σ 1 11 = 12 := by simpa using hs_0
    have hacc_0 : σ 1 11 = 12 := hq_0
    have hs_1 : σ 1 (19 ^ 1) = 20 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 19)]
      norm_num
    have hq_1 : σ 1 19 = 20 := by simpa using hs_1
    have hacc_1 : σ 1 209 = 240 := by
      rw [show (209 : ℕ) = 11 * 19 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n210 : (σ 1 210 * 55440) ^ 28 * 55440 < (232128 * 210) ^ 28 * 210 := by
  have hs : σ 1 210 = 576 := by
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
    have hs_2 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_2 : σ 1 5 = 6 := by simpa using hs_2
    have hacc_2 : σ 1 30 = 72 := by
      rw [show (30 : ℕ) = 6 * 5 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    have hs_3 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_3 : σ 1 7 = 8 := by simpa using hs_3
    have hacc_3 : σ 1 210 = 576 := by
      rw [show (210 : ℕ) = 30 * 7 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_2, hq_3]
      norm_num
    exact hacc_3
  rw [hs]
  norm_num

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact robin_shell_n196
  · exact robin_shell_n197
  · exact robin_shell_n198
  · exact robin_shell_n199
  · exact robin_shell_n200
  · exact robin_shell_n201
  · exact robin_shell_n202
  · exact robin_shell_n203
  · exact robin_shell_n204
  · exact robin_shell_n205
  · exact robin_shell_n206
  · exact robin_shell_n207
  · exact robin_shell_n208
  · exact robin_shell_n209
  · exact robin_shell_n210
