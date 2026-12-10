import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1
import Mathlib

/-!
# Structural Reduction `RiemannHypothesis.lagarias_criterion_rhs.R1.H2.R1.H1.R1`
-/

namespace OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1

open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 15 →
    (σ 1 n * 55440) ^ 28 * 55440 < (232128 * n) ^ 28 * n

def H2 : Prop :=
  ∀ n : ℕ, 15 < n → n ≤ 5040 →
    (σ 1 n * 55440) ^ 28 * 55440 < (232128 * n) ^ 28 * n

lemma sigma_55440_eq : σ 1 55440 = 232128 := by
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

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1.H1 := by
  intro h1 h2 n hn0 h5040
  rw [sigma_55440_eq]
  by_cases hle : n ≤ 15
  · exact h1 n (Nat.pos_of_ne_zero hn0) hle
  · exact h2 n (by omega) h5040

end OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H1_R1
