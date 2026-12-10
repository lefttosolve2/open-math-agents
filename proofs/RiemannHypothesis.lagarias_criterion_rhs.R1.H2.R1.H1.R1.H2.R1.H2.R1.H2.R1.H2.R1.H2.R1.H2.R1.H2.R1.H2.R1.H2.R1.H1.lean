import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Formal Proof of `RiemannHypothesis.lagarias_criterion_rhs.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`
-/

open scoped ArithmeticFunction.sigma

lemma robin_shell_n136 : (σ 1 136 * 55440) ^ 28 * 55440 < (232128 * 136) ^ 28 * 136 := by
  have hs : σ 1 136 = 270 := by
    have hs_0 : σ 1 (2 ^ 3) = 15 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 8 = 15 := by simpa using hs_0
    have hacc_0 : σ 1 8 = 15 := hq_0
    have hs_1 : σ 1 (17 ^ 1) = 18 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 17)]
      norm_num
    have hq_1 : σ 1 17 = 18 := by simpa using hs_1
    have hacc_1 : σ 1 136 = 270 := by
      rw [show (136 : ℕ) = 8 * 17 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n137 : (σ 1 137 * 55440) ^ 28 * 55440 < (232128 * 137) ^ 28 * 137 := by
  have hs : σ 1 137 = 138 := by
    have hs_0 : σ 1 (137 ^ 1) = 138 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 137)]
      norm_num
    have hq_0 : σ 1 137 = 138 := by simpa using hs_0
    have hacc_0 : σ 1 137 = 138 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n138 : (σ 1 138 * 55440) ^ 28 * 55440 < (232128 * 138) ^ 28 * 138 := by
  have hs : σ 1 138 = 288 := by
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
    have hs_2 : σ 1 (23 ^ 1) = 24 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 23)]
      norm_num
    have hq_2 : σ 1 23 = 24 := by simpa using hs_2
    have hacc_2 : σ 1 138 = 288 := by
      rw [show (138 : ℕ) = 6 * 23 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n139 : (σ 1 139 * 55440) ^ 28 * 55440 < (232128 * 139) ^ 28 * 139 := by
  have hs : σ 1 139 = 140 := by
    have hs_0 : σ 1 (139 ^ 1) = 140 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 139)]
      norm_num
    have hq_0 : σ 1 139 = 140 := by simpa using hs_0
    have hacc_0 : σ 1 139 = 140 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n140 : (σ 1 140 * 55440) ^ 28 * 55440 < (232128 * 140) ^ 28 * 140 := by
  have hs : σ 1 140 = 336 := by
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
    have hs_2 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_2 : σ 1 7 = 8 := by simpa using hs_2
    have hacc_2 : σ 1 140 = 336 := by
      rw [show (140 : ℕ) = 20 * 7 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n141 : (σ 1 141 * 55440) ^ 28 * 55440 < (232128 * 141) ^ 28 * 141 := by
  have hs : σ 1 141 = 192 := by
    have hs_0 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 3 = 4 := by simpa using hs_0
    have hacc_0 : σ 1 3 = 4 := hq_0
    have hs_1 : σ 1 (47 ^ 1) = 48 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 47)]
      norm_num
    have hq_1 : σ 1 47 = 48 := by simpa using hs_1
    have hacc_1 : σ 1 141 = 192 := by
      rw [show (141 : ℕ) = 3 * 47 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n142 : (σ 1 142 * 55440) ^ 28 * 55440 < (232128 * 142) ^ 28 * 142 := by
  have hs : σ 1 142 = 216 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (71 ^ 1) = 72 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 71)]
      norm_num
    have hq_1 : σ 1 71 = 72 := by simpa using hs_1
    have hacc_1 : σ 1 142 = 216 := by
      rw [show (142 : ℕ) = 2 * 71 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n143 : (σ 1 143 * 55440) ^ 28 * 55440 < (232128 * 143) ^ 28 * 143 := by
  have hs : σ 1 143 = 168 := by
    have hs_0 : σ 1 (11 ^ 1) = 12 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 11)]
      norm_num
    have hq_0 : σ 1 11 = 12 := by simpa using hs_0
    have hacc_0 : σ 1 11 = 12 := hq_0
    have hs_1 : σ 1 (13 ^ 1) = 14 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 13)]
      norm_num
    have hq_1 : σ 1 13 = 14 := by simpa using hs_1
    have hacc_1 : σ 1 143 = 168 := by
      rw [show (143 : ℕ) = 11 * 13 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n144 : (σ 1 144 * 55440) ^ 28 * 55440 < (232128 * 144) ^ 28 * 144 := by
  have hs : σ 1 144 = 403 := by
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
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n145 : (σ 1 145 * 55440) ^ 28 * 55440 < (232128 * 145) ^ 28 * 145 := by
  have hs : σ 1 145 = 180 := by
    have hs_0 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_0 : σ 1 5 = 6 := by simpa using hs_0
    have hacc_0 : σ 1 5 = 6 := hq_0
    have hs_1 : σ 1 (29 ^ 1) = 30 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 29)]
      norm_num
    have hq_1 : σ 1 29 = 30 := by simpa using hs_1
    have hacc_1 : σ 1 145 = 180 := by
      rw [show (145 : ℕ) = 5 * 29 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n146 : (σ 1 146 * 55440) ^ 28 * 55440 < (232128 * 146) ^ 28 * 146 := by
  have hs : σ 1 146 = 222 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (73 ^ 1) = 74 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 73)]
      norm_num
    have hq_1 : σ 1 73 = 74 := by simpa using hs_1
    have hacc_1 : σ 1 146 = 222 := by
      rw [show (146 : ℕ) = 2 * 73 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n147 : (σ 1 147 * 55440) ^ 28 * 55440 < (232128 * 147) ^ 28 * 147 := by
  have hs : σ 1 147 = 228 := by
    have hs_0 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 3 = 4 := by simpa using hs_0
    have hacc_0 : σ 1 3 = 4 := hq_0
    have hs_1 : σ 1 (7 ^ 2) = 57 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_1 : σ 1 49 = 57 := by simpa using hs_1
    have hacc_1 : σ 1 147 = 228 := by
      rw [show (147 : ℕ) = 3 * 49 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n148 : (σ 1 148 * 55440) ^ 28 * 55440 < (232128 * 148) ^ 28 * 148 := by
  have hs : σ 1 148 = 266 := by
    have hs_0 : σ 1 (2 ^ 2) = 7 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 4 = 7 := by simpa using hs_0
    have hacc_0 : σ 1 4 = 7 := hq_0
    have hs_1 : σ 1 (37 ^ 1) = 38 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 37)]
      norm_num
    have hq_1 : σ 1 37 = 38 := by simpa using hs_1
    have hacc_1 : σ 1 148 = 266 := by
      rw [show (148 : ℕ) = 4 * 37 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n149 : (σ 1 149 * 55440) ^ 28 * 55440 < (232128 * 149) ^ 28 * 149 := by
  have hs : σ 1 149 = 150 := by
    have hs_0 : σ 1 (149 ^ 1) = 150 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 149)]
      norm_num
    have hq_0 : σ 1 149 = 150 := by simpa using hs_0
    have hacc_0 : σ 1 149 = 150 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n150 : (σ 1 150 * 55440) ^ 28 * 55440 < (232128 * 150) ^ 28 * 150 := by
  have hs : σ 1 150 = 372 := by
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
    have hs_2 : σ 1 (5 ^ 2) = 31 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_2 : σ 1 25 = 31 := by simpa using hs_2
    have hacc_2 : σ 1 150 = 372 := by
      rw [show (150 : ℕ) = 6 * 25 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact robin_shell_n136
  · exact robin_shell_n137
  · exact robin_shell_n138
  · exact robin_shell_n139
  · exact robin_shell_n140
  · exact robin_shell_n141
  · exact robin_shell_n142
  · exact robin_shell_n143
  · exact robin_shell_n144
  · exact robin_shell_n145
  · exact robin_shell_n146
  · exact robin_shell_n147
  · exact robin_shell_n148
  · exact robin_shell_n149
  · exact robin_shell_n150
