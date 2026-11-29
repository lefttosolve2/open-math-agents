import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3
import Mathlib

/-! Proof of the prime-count and odd-tail pinching step. -/

namespace ProofR1H2R2H1R3H3

open OMA.R_Erdos1052_erdos_1052_R1

theorem h3 : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3.H3 := by
  intro n hn h3dvd hrat
  refine ⟨card_primeFactors_le hn, ?_⟩
  intro ha3
  have hnpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hnpos.ne'
  have heven : (1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ 9 / 8 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 3)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha3)
    norm_num at hinv
    linarith
  have he3pos : 0 < n.factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd hn0 h3dvd
  have hthree : (1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹ ≤ 4 / 3 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℚ) < (3 : ℚ) ^ 1)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 3) he3pos)
    norm_num at hinv
    linarith
  have hTnn : 0 ≤ (1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹ := by positivity
  have hPnn : 0 ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3,
      (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hET : ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) ≤ 3 / 2 := by
    have hmul := mul_le_mul heven hthree hTnn (by norm_num : (0 : ℚ) ≤ 9 / 8)
    linarith
  nlinarith only [hrat, hET, hPnn]

end ProofR1H2R2H1R3H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3.H3 :=
  ProofR1H2R2H1R3H3.h3
