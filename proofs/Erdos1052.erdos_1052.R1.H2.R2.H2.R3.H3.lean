import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3
import Mathlib

/-! Proof of the prime-count and odd-tail pinching step in the `2 mod 4` branch. -/

namespace ProofR1H2R2H2R3H3

open OMA.R_Erdos1052_erdos_1052_R1

theorem h3 : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3.H3 := by
  intro n hn hmod h5dvd hrat
  refine ⟨card_primeFactors_le hn, ?_⟩
  have hnpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hnpos.ne'
  have ha2 : 2 ≤ padicValNat 2 n := by omega
  have heven : (1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ 5 / 4 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 2)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha2)
    norm_num at hinv
    linarith
  have he5pos : 0 < n.factorization 5 :=
    Nat.prime_five.factorization_pos_of_dvd hn0 h5dvd
  have hfive : (1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹ ≤ 6 / 5 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℚ) < (5 : ℚ) ^ 1)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 5) he5pos)
    norm_num at hinv
    linarith
  have hTnn : 0 ≤ (1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹ := by positivity
  have hPnn : 0 ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 5,
      (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hET : ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) ≤ 3 / 2 := by
    have hmul := mul_le_mul heven hfive hTnn (by norm_num : (0 : ℚ) ≤ 5 / 4)
    linarith
  nlinarith only [hrat, hET, hPnn]

end ProofR1H2R2H2R3H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3.H3 :=
  ProofR1H2R2H2R3H3.h3
