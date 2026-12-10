import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Formal Proof of `RiemannHypothesis.lagarias_criterion_rhs.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`
-/

open scoped ArithmeticFunction.sigma

lemma robin_shell_n151 : (σ 1 151 * 55440) ^ 28 * 55440 < (232128 * 151) ^ 28 * 151 := by
  have hs : σ 1 151 = 152 := by
    have hs_0 : σ 1 (151 ^ 1) = 152 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 151)]
      norm_num
    have hq_0 : σ 1 151 = 152 := by simpa using hs_0
    have hacc_0 : σ 1 151 = 152 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n152 : (σ 1 152 * 55440) ^ 28 * 55440 < (232128 * 152) ^ 28 * 152 := by
  have hs : σ 1 152 = 300 := by
    have hs_0 : σ 1 (2 ^ 3) = 15 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 8 = 15 := by simpa using hs_0
    have hacc_0 : σ 1 8 = 15 := hq_0
    have hs_1 : σ 1 (19 ^ 1) = 20 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 19)]
      norm_num
    have hq_1 : σ 1 19 = 20 := by simpa using hs_1
    have hacc_1 : σ 1 152 = 300 := by
      rw [show (152 : ℕ) = 8 * 19 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n153 : (σ 1 153 * 55440) ^ 28 * 55440 < (232128 * 153) ^ 28 * 153 := by
  have hs : σ 1 153 = 234 := by
    have hs_0 : σ 1 (3 ^ 2) = 13 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 9 = 13 := by simpa using hs_0
    have hacc_0 : σ 1 9 = 13 := hq_0
    have hs_1 : σ 1 (17 ^ 1) = 18 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 17)]
      norm_num
    have hq_1 : σ 1 17 = 18 := by simpa using hs_1
    have hacc_1 : σ 1 153 = 234 := by
      rw [show (153 : ℕ) = 9 * 17 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n154 : (σ 1 154 * 55440) ^ 28 * 55440 < (232128 * 154) ^ 28 * 154 := by
  have hs : σ 1 154 = 288 := by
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
    have hs_2 : σ 1 (11 ^ 1) = 12 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 11)]
      norm_num
    have hq_2 : σ 1 11 = 12 := by simpa using hs_2
    have hacc_2 : σ 1 154 = 288 := by
      rw [show (154 : ℕ) = 14 * 11 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n155 : (σ 1 155 * 55440) ^ 28 * 55440 < (232128 * 155) ^ 28 * 155 := by
  have hs : σ 1 155 = 192 := by
    have hs_0 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_0 : σ 1 5 = 6 := by simpa using hs_0
    have hacc_0 : σ 1 5 = 6 := hq_0
    have hs_1 : σ 1 (31 ^ 1) = 32 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 31)]
      norm_num
    have hq_1 : σ 1 31 = 32 := by simpa using hs_1
    have hacc_1 : σ 1 155 = 192 := by
      rw [show (155 : ℕ) = 5 * 31 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n156 : (σ 1 156 * 55440) ^ 28 * 55440 < (232128 * 156) ^ 28 * 156 := by
  have hs : σ 1 156 = 392 := by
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
    have hs_2 : σ 1 (13 ^ 1) = 14 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 13)]
      norm_num
    have hq_2 : σ 1 13 = 14 := by simpa using hs_2
    have hacc_2 : σ 1 156 = 392 := by
      rw [show (156 : ℕ) = 12 * 13 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

lemma robin_shell_n157 : (σ 1 157 * 55440) ^ 28 * 55440 < (232128 * 157) ^ 28 * 157 := by
  have hs : σ 1 157 = 158 := by
    have hs_0 : σ 1 (157 ^ 1) = 158 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 157)]
      norm_num
    have hq_0 : σ 1 157 = 158 := by simpa using hs_0
    have hacc_0 : σ 1 157 = 158 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n158 : (σ 1 158 * 55440) ^ 28 * 55440 < (232128 * 158) ^ 28 * 158 := by
  have hs : σ 1 158 = 240 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (79 ^ 1) = 80 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 79)]
      norm_num
    have hq_1 : σ 1 79 = 80 := by simpa using hs_1
    have hacc_1 : σ 1 158 = 240 := by
      rw [show (158 : ℕ) = 2 * 79 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n159 : (σ 1 159 * 55440) ^ 28 * 55440 < (232128 * 159) ^ 28 * 159 := by
  have hs : σ 1 159 = 216 := by
    have hs_0 : σ 1 (3 ^ 1) = 4 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_0 : σ 1 3 = 4 := by simpa using hs_0
    have hacc_0 : σ 1 3 = 4 := hq_0
    have hs_1 : σ 1 (53 ^ 1) = 54 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 53)]
      norm_num
    have hq_1 : σ 1 53 = 54 := by simpa using hs_1
    have hacc_1 : σ 1 159 = 216 := by
      rw [show (159 : ℕ) = 3 * 53 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n160 : (σ 1 160 * 55440) ^ 28 * 55440 < (232128 * 160) ^ 28 * 160 := by
  have hs : σ 1 160 = 378 := by
    have hs_0 : σ 1 (2 ^ 5) = 63 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 32 = 63 := by simpa using hs_0
    have hacc_0 : σ 1 32 = 63 := hq_0
    have hs_1 : σ 1 (5 ^ 1) = 6 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num
    have hq_1 : σ 1 5 = 6 := by simpa using hs_1
    have hacc_1 : σ 1 160 = 378 := by
      rw [show (160 : ℕ) = 32 * 5 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n161 : (σ 1 161 * 55440) ^ 28 * 55440 < (232128 * 161) ^ 28 * 161 := by
  have hs : σ 1 161 = 192 := by
    have hs_0 : σ 1 (7 ^ 1) = 8 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
      norm_num
    have hq_0 : σ 1 7 = 8 := by simpa using hs_0
    have hacc_0 : σ 1 7 = 8 := hq_0
    have hs_1 : σ 1 (23 ^ 1) = 24 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 23)]
      norm_num
    have hq_1 : σ 1 23 = 24 := by simpa using hs_1
    have hacc_1 : σ 1 161 = 192 := by
      rw [show (161 : ℕ) = 7 * 23 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n162 : (σ 1 162 * 55440) ^ 28 * 55440 < (232128 * 162) ^ 28 * 162 := by
  have hs : σ 1 162 = 363 := by
    have hs_0 : σ 1 (2 ^ 1) = 3 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 2 = 3 := by simpa using hs_0
    have hacc_0 : σ 1 2 = 3 := hq_0
    have hs_1 : σ 1 (3 ^ 4) = 121 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num
    have hq_1 : σ 1 81 = 121 := by simpa using hs_1
    have hacc_1 : σ 1 162 = 363 := by
      rw [show (162 : ℕ) = 2 * 81 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n163 : (σ 1 163 * 55440) ^ 28 * 55440 < (232128 * 163) ^ 28 * 163 := by
  have hs : σ 1 163 = 164 := by
    have hs_0 : σ 1 (163 ^ 1) = 164 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 163)]
      norm_num
    have hq_0 : σ 1 163 = 164 := by simpa using hs_0
    have hacc_0 : σ 1 163 = 164 := hq_0
    exact hacc_0
  rw [hs]
  norm_num

lemma robin_shell_n164 : (σ 1 164 * 55440) ^ 28 * 55440 < (232128 * 164) ^ 28 * 164 := by
  have hs : σ 1 164 = 294 := by
    have hs_0 : σ 1 (2 ^ 2) = 7 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
      norm_num
    have hq_0 : σ 1 4 = 7 := by simpa using hs_0
    have hacc_0 : σ 1 4 = 7 := hq_0
    have hs_1 : σ 1 (41 ^ 1) = 42 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 41)]
      norm_num
    have hq_1 : σ 1 41 = 42 := by simpa using hs_1
    have hacc_1 : σ 1 164 = 294 := by
      rw [show (164 : ℕ) = 4 * 41 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_0, hq_1]
      norm_num
    exact hacc_1
  rw [hs]
  norm_num

lemma robin_shell_n165 : (σ 1 165 * 55440) ^ 28 * 55440 < (232128 * 165) ^ 28 * 165 := by
  have hs : σ 1 165 = 288 := by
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
    have hs_2 : σ 1 (11 ^ 1) = 12 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 11)]
      norm_num
    have hq_2 : σ 1 11 = 12 := by simpa using hs_2
    have hacc_2 : σ 1 165 = 288 := by
      rw [show (165 : ℕ) = 15 * 11 by norm_num,
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
        hacc_1, hq_2]
      norm_num
    exact hacc_2
  rw [hs]
  norm_num

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact robin_shell_n151
  · exact robin_shell_n152
  · exact robin_shell_n153
  · exact robin_shell_n154
  · exact robin_shell_n155
  · exact robin_shell_n156
  · exact robin_shell_n157
  · exact robin_shell_n158
  · exact robin_shell_n159
  · exact robin_shell_n160
  · exact robin_shell_n161
  · exact robin_shell_n162
  · exact robin_shell_n163
  · exact robin_shell_n164
  · exact robin_shell_n165
