import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H3

1. `card_primeFactors_le hn` bounds `n.primeFactors.card ≤ padicValNat 2 n + 2`.
2. Since `a % 4 = 2` gives `2 ≤ a` (`1 + 2 ^ (-a) ≤ 5 / 4`) and `5 ∣ n` gives `1 ≤ e_5`
   (`1 + 5 ^ (-e_5) ≤ 6 / 5`), their product is at most `(5 / 4) * (6 / 5) = 3 / 2`,
   forcing the remaining odd abundancy product to be at least `4 / 3`.

Credit: @DPS0340
-/

namespace ProofR1H2R2H2R3H3

open OMA.R_Erdos1052_erdos_1052_R1

theorem h3 : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3.H3 := by
  intro n hn hmod h5n hrat
  refine ⟨card_primeFactors_le hn, ?_⟩
  have ha2 : 2 ≤ padicValNat 2 n := by omega
  have h5pos : 1 ≤ n.factorization 5 :=
    Nat.prime_five.factorization_pos_of_dvd hn.2.ne' h5n
  have h2le : (1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ 5 / 4 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 2)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha2)
    norm_num at hinv
    linarith
  have h5le : (1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹ ≤ 6 / 5 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℚ) < 5 ^ 1)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 5) h5pos)
    norm_num at hinv
    linarith
  have h5nn : (0 : ℚ) ≤ 1 + ((5 : ℚ) ^ n.factorization 5)⁻¹ := by positivity
  have hprod12 : ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) ≤ 3 / 2 := by
    have hmul := mul_le_mul h2le h5le h5nn (by norm_num : (0 : ℚ) ≤ 5 / 4)
    linarith
  have hrest_nn : (0 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.prod_nonneg fun _ _ => by positivity
  nlinarith only [hrat, hprod12, hrest_nn]

end ProofR1H2R2H2R3H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3.H3 :=
  ProofR1H2R2H2R3H3.h3
