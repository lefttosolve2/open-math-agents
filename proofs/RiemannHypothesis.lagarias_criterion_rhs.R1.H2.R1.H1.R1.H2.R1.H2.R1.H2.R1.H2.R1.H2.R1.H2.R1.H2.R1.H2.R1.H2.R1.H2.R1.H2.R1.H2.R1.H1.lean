import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Formal Proof of `RiemannHypothesis.lagarias_criterion_rhs.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`
-/

open scoped ArithmeticFunction.sigma

lemma robin_shell_n181 : (σ 1 181 * 55440) ^ 28 * 55440 < (232128 * 181) ^ 28 * 181 := by
  have hs : σ 1 181 = 182 := by
    have hs_0 : σ 1 (181 ^ 1) = 182 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 181)]
      norm_num
    have hq_0 : σ 1 181 = 182 := by simpa using hs_0
    have hacc_0 : σ 1 181 = 182 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n182 : (σ 1 182 * 55440) ^ 28 * 55440 < (232128 * 182) ^ 28 * 182 := by
  have hs : σ 1 182 = 336 := by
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
    have hs_2 : σ 1 (13 ^ 1) = 14 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 13)]
      norm_num
    have hq_2 : σ 1 13 = 14 := by simpa using hs_2
    have hacc_2 : σ 1 182 = 336 := by
      rw [show (182 : ℕ) = 14 * 13 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n183 : (σ 1 183 * 55440) ^ 28 * 55440 < (232128 * 183) ^ 28 * 183 := by
  have hs : σ 1 183 = 248 := by
    have hs_0 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 3 = 4 := by simpa using hs_0
    have hacc_0 : σ 1 3 = 4 := hq_0
    have hs_1 : σ 1 (61 ^ 1) = 62 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 61)]
      norm_num
    have hq_1 : σ 1 61 = 62 := by simpa using hs_1
    have hacc_1 : σ 1 183 = 248 := by
      rw [show (183 : ℕ) = 3 * 61 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n184 : (σ 1 184 * 55440) ^ 28 * 55440 < (232128 * 184) ^ 28 * 184 := by
  have hs : σ 1 184 = 360 := by
    have hs_0 : σ 1 (2 ^ 3) = 15 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 8 = 15 := by simpa using hs_0
    have hacc_0 : σ 1 8 = 15 := hq_0
    have hs_1 : σ 1 (23 ^ 1) = 24 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 23)]
      norm_num
    have hq_1 : σ 1 23 = 24 := by simpa using hs_1
    have hacc_1 : σ 1 184 = 360 := by
      rw [show (184 : ℕ) = 8 * 23 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n185 : (σ 1 185 * 55440) ^ 28 * 55440 < (232128 * 185) ^ 28 * 185 := by
  have hs : σ 1 185 = 228 := by
    have hs_0 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_0 : σ 1 5 = 6 := by simpa using hs_0
    have hacc_0 : σ 1 5 = 6 := hq_0
    have hs_1 : σ 1 (37 ^ 1) = 38 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 37)]
      norm_num
    have hq_1 : σ 1 37 = 38 := by simpa using hs_1
    have hacc_1 : σ 1 185 = 228 := by
      rw [show (185 : ℕ) = 5 * 37 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n186 : (σ 1 186 * 55440) ^ 28 * 55440 < (232128 * 186) ^ 28 * 186 := by
  have hs : σ 1 186 = 384 := by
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
    have hs_2 : σ 1 (31 ^ 1) = 32 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 31)]
      norm_num
    have hq_2 : σ 1 31 = 32 := by simpa using hs_2
    have hacc_2 : σ 1 186 = 384 := by
      rw [show (186 : ℕ) = 6 * 31 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n187 : (σ 1 187 * 55440) ^ 28 * 55440 < (232128 * 187) ^ 28 * 187 := by
  have hs : σ 1 187 = 216 := by
    have hs_0 : σ 1 (11 ^ 1) = 12 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 11)]
      norm_num
    have hq_0 : σ 1 11 = 12 := by simpa using hs_0
    have hacc_0 : σ 1 11 = 12 := hq_0
    have hs_1 : σ 1 (17 ^ 1) = 18 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 17)]
      norm_num
    have hq_1 : σ 1 17 = 18 := by simpa using hs_1
    have hacc_1 : σ 1 187 = 216 := by
      rw [show (187 : ℕ) = 11 * 17 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n188 : (σ 1 188 * 55440) ^ 28 * 55440 < (232128 * 188) ^ 28 * 188 := by
  have hs : σ 1 188 = 336 := by
    have hs_0 : σ 1 (2 ^ 2) = 7 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 4 = 7 := by simpa using hs_0
    have hacc_0 : σ 1 4 = 7 := hq_0
    have hs_1 : σ 1 (47 ^ 1) = 48 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 47)]
      norm_num
    have hq_1 : σ 1 47 = 48 := by simpa using hs_1
    have hacc_1 : σ 1 188 = 336 := by
      rw [show (188 : ℕ) = 4 * 47 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n189 : (σ 1 189 * 55440) ^ 28 * 55440 < (232128 * 189) ^ 28 * 189 := by
  have hs : σ 1 189 = 320 := by
    have hs_0 : σ 1 (3 ^ 3) = 40 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 27 = 40 := by simpa using hs_0
    have hacc_0 : σ 1 27 = 40 := hq_0
    have hs_1 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_1 : σ 1 7 = 8 := by simpa using hs_1
    have hacc_1 : σ 1 189 = 320 := by
      rw [show (189 : ℕ) = 27 * 7 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n190 : (σ 1 190 * 55440) ^ 28 * 55440 < (232128 * 190) ^ 28 * 190 := by
  have hs : σ 1 190 = 360 := by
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
    have hs_2 : σ 1 (19 ^ 1) = 20 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 19)]
      norm_num
    have hq_2 : σ 1 19 = 20 := by simpa using hs_2
    have hacc_2 : σ 1 190 = 360 := by
      rw [show (190 : ℕ) = 10 * 19 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n191 : (σ 1 191 * 55440) ^ 28 * 55440 < (232128 * 191) ^ 28 * 191 := by
  have hs : σ 1 191 = 192 := by
    have hs_0 : σ 1 (191 ^ 1) = 192 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 191)]
      norm_num
    have hq_0 : σ 1 191 = 192 := by simpa using hs_0
    have hacc_0 : σ 1 191 = 192 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n192 : (σ 1 192 * 55440) ^ 28 * 55440 < (232128 * 192) ^ 28 * 192 := by
  have hs : σ 1 192 = 508 := by
    have hs_0 : σ 1 (2 ^ 6) = 127 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 64 = 127 := by simpa using hs_0
    have hacc_0 : σ 1 64 = 127 := hq_0
    have hs_1 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_1 : σ 1 3 = 4 := by simpa using hs_1
    have hacc_1 : σ 1 192 = 508 := by
      rw [show (192 : ℕ) = 64 * 3 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n193 : (σ 1 193 * 55440) ^ 28 * 55440 < (232128 * 193) ^ 28 * 193 := by
  have hs : σ 1 193 = 194 := by
    have hs_0 : σ 1 (193 ^ 1) = 194 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 193)]
      norm_num
    have hq_0 : σ 1 193 = 194 := by simpa using hs_0
    have hacc_0 : σ 1 193 = 194 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n194 : (σ 1 194 * 55440) ^ 28 * 55440 < (232128 * 194) ^ 28 * 194 := by
  have hs : σ 1 194 = 294 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (97 ^ 1) = 98 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 97)]
      norm_num
    have hq_1 : σ 1 97 = 98 := by simpa using hs_1
    have hacc_1 : σ 1 194 = 294 := by
      rw [show (194 : ℕ) = 2 * 97 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n195 : (σ 1 195 * 55440) ^ 28 * 55440 < (232128 * 195) ^ 28 * 195 := by
  have hs : σ 1 195 = 336 := by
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
    have hs_2 : σ 1 (13 ^ 1) = 14 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 13)]
      norm_num
    have hq_2 : σ 1 13 = 14 := by simpa using hs_2
    have hacc_2 : σ 1 195 = 336 := by
      rw [show (195 : ℕ) = 15 * 13 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact robin_shell_n181
  · exact robin_shell_n182
  · exact robin_shell_n183
  · exact robin_shell_n184
  · exact robin_shell_n185
  · exact robin_shell_n186
  · exact robin_shell_n187
  · exact robin_shell_n188
  · exact robin_shell_n189
  · exact robin_shell_n190
  · exact robin_shell_n191
  · exact robin_shell_n192
  · exact robin_shell_n193
  · exact robin_shell_n194
  · exact robin_shell_n195
