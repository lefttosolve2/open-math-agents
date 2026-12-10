import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Formal Proof of `RiemannHypothesis.lagarias_criterion_rhs.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`
-/

open scoped ArithmeticFunction.sigma

lemma robin_shell_n166 : (σ 1 166 * 55440) ^ 28 * 55440 < (232128 * 166) ^ 28 * 166 := by
  have hs : σ 1 166 = 252 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (83 ^ 1) = 84 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 83)]
      norm_num
    have hq_1 : σ 1 83 = 84 := by simpa using hs_1
    have hacc_1 : σ 1 166 = 252 := by
      rw [show (166 : ℕ) = 2 * 83 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n167 : (σ 1 167 * 55440) ^ 28 * 55440 < (232128 * 167) ^ 28 * 167 := by
  have hs : σ 1 167 = 168 := by
    have hs_0 : σ 1 (167 ^ 1) = 168 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 167)]
      norm_num
    have hq_0 : σ 1 167 = 168 := by simpa using hs_0
    have hacc_0 : σ 1 167 = 168 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n168 : (σ 1 168 * 55440) ^ 28 * 55440 < (232128 * 168) ^ 28 * 168 := by
  have hs : σ 1 168 = 480 := by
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
    have hs_2 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_2 : σ 1 7 = 8 := by simpa using hs_2
    have hacc_2 : σ 1 168 = 480 := by
      rw [show (168 : ℕ) = 24 * 7 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n169 : (σ 1 169 * 55440) ^ 28 * 55440 < (232128 * 169) ^ 28 * 169 := by
  have hs : σ 1 169 = 183 := by
    have hs_0 : σ 1 (13 ^ 2) = 183 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 13)]
      norm_num
    have hq_0 : σ 1 169 = 183 := by simpa using hs_0
    have hacc_0 : σ 1 169 = 183 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n170 : (σ 1 170 * 55440) ^ 28 * 55440 < (232128 * 170) ^ 28 * 170 := by
  have hs : σ 1 170 = 324 := by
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
    have hs_2 : σ 1 (17 ^ 1) = 18 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 17)]
      norm_num
    have hq_2 : σ 1 17 = 18 := by simpa using hs_2
    have hacc_2 : σ 1 170 = 324 := by
      rw [show (170 : ℕ) = 10 * 17 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n171 : (σ 1 171 * 55440) ^ 28 * 55440 < (232128 * 171) ^ 28 * 171 := by
  have hs : σ 1 171 = 260 := by
    have hs_0 : σ 1 (3 ^ 2) = 13 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 9 = 13 := by simpa using hs_0
    have hacc_0 : σ 1 9 = 13 := hq_0
    have hs_1 : σ 1 (19 ^ 1) = 20 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 19)]
      norm_num
    have hq_1 : σ 1 19 = 20 := by simpa using hs_1
    have hacc_1 : σ 1 171 = 260 := by
      rw [show (171 : ℕ) = 9 * 19 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n172 : (σ 1 172 * 55440) ^ 28 * 55440 < (232128 * 172) ^ 28 * 172 := by
  have hs : σ 1 172 = 308 := by
    have hs_0 : σ 1 (2 ^ 2) = 7 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 4 = 7 := by simpa using hs_0
    have hacc_0 : σ 1 4 = 7 := hq_0
    have hs_1 : σ 1 (43 ^ 1) = 44 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 43)]
      norm_num
    have hq_1 : σ 1 43 = 44 := by simpa using hs_1
    have hacc_1 : σ 1 172 = 308 := by
      rw [show (172 : ℕ) = 4 * 43 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n173 : (σ 1 173 * 55440) ^ 28 * 55440 < (232128 * 173) ^ 28 * 173 := by
  have hs : σ 1 173 = 174 := by
    have hs_0 : σ 1 (173 ^ 1) = 174 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 173)]
      norm_num
    have hq_0 : σ 1 173 = 174 := by simpa using hs_0
    have hacc_0 : σ 1 173 = 174 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n174 : (σ 1 174 * 55440) ^ 28 * 55440 < (232128 * 174) ^ 28 * 174 := by
  have hs : σ 1 174 = 360 := by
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
    have hs_2 : σ 1 (29 ^ 1) = 30 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 29)]
      norm_num
    have hq_2 : σ 1 29 = 30 := by simpa using hs_2
    have hacc_2 : σ 1 174 = 360 := by
      rw [show (174 : ℕ) = 6 * 29 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n175 : (σ 1 175 * 55440) ^ 28 * 55440 < (232128 * 175) ^ 28 * 175 := by
  have hs : σ 1 175 = 248 := by
    have hs_0 : σ 1 (5 ^ 2) = 31 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_0 : σ 1 25 = 31 := by simpa using hs_0
    have hacc_0 : σ 1 25 = 31 := hq_0
    have hs_1 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_1 : σ 1 7 = 8 := by simpa using hs_1
    have hacc_1 : σ 1 175 = 248 := by
      rw [show (175 : ℕ) = 25 * 7 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n176 : (σ 1 176 * 55440) ^ 28 * 55440 < (232128 * 176) ^ 28 * 176 := by
  have hs : σ 1 176 = 372 := by
    have hs_0 : σ 1 (2 ^ 4) = 31 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 16 = 31 := by simpa using hs_0
    have hacc_0 : σ 1 16 = 31 := hq_0
    have hs_1 : σ 1 (11 ^ 1) = 12 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 11)]
      norm_num
    have hq_1 : σ 1 11 = 12 := by simpa using hs_1
    have hacc_1 : σ 1 176 = 372 := by
      rw [show (176 : ℕ) = 16 * 11 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n177 : (σ 1 177 * 55440) ^ 28 * 55440 < (232128 * 177) ^ 28 * 177 := by
  have hs : σ 1 177 = 240 := by
    have hs_0 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 3 = 4 := by simpa using hs_0
    have hacc_0 : σ 1 3 = 4 := hq_0
    have hs_1 : σ 1 (59 ^ 1) = 60 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 59)]
      norm_num
    have hq_1 : σ 1 59 = 60 := by simpa using hs_1
    have hacc_1 : σ 1 177 = 240 := by
      rw [show (177 : ℕ) = 3 * 59 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n178 : (σ 1 178 * 55440) ^ 28 * 55440 < (232128 * 178) ^ 28 * 178 := by
  have hs : σ 1 178 = 270 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (89 ^ 1) = 90 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 89)]
      norm_num
    have hq_1 : σ 1 89 = 90 := by simpa using hs_1
    have hacc_1 : σ 1 178 = 270 := by
      rw [show (178 : ℕ) = 2 * 89 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n179 : (σ 1 179 * 55440) ^ 28 * 55440 < (232128 * 179) ^ 28 * 179 := by
  have hs : σ 1 179 = 180 := by
    have hs_0 : σ 1 (179 ^ 1) = 180 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 179)]
      norm_num
    have hq_0 : σ 1 179 = 180 := by simpa using hs_0
    have hacc_0 : σ 1 179 = 180 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n180 : (σ 1 180 * 55440) ^ 28 * 55440 < (232128 * 180) ^ 28 * 180 := by
  have hs : σ 1 180 = 546 := by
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
    exact hacc_2
  rw [hs]
  norm_num

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact robin_shell_n166
  · exact robin_shell_n167
  · exact robin_shell_n168
  · exact robin_shell_n169
  · exact robin_shell_n170
  · exact robin_shell_n171
  · exact robin_shell_n172
  · exact robin_shell_n173
  · exact robin_shell_n174
  · exact robin_shell_n175
  · exact robin_shell_n176
  · exact robin_shell_n177
  · exact robin_shell_n178
  · exact robin_shell_n179
  · exact robin_shell_n180
