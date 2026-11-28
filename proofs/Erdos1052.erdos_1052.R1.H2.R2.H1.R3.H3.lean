import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H3

1. `card_primeFactors_le hn` bounds `n.primeFactors.card ≤ padicValNat 2 n + 2`.
2. When `3 ≤ a`, `1 + 2 ^ (-a) ≤ 9 / 8` and `1 + 3 ^ (-e_3) ≤ 4 / 3`, so their product is at most
   `3 / 2`, forcing the remaining odd abundancy product to be at least `4 / 3`.

Credit: @DPS0340
-/

namespace ProofR1H2R2H1R3H3

open OMA.R_Erdos1052_erdos_1052_R1

theorem h3 : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3.H3 := by
  intro n hn h3n hrat
  refine ⟨card_primeFactors_le hn, fun ha3 => ?_⟩
  have h3pos : 1 ≤ n.factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd hn.2.ne' h3n
  have h2le : (1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ 9 / 8 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 3)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha3)
    norm_num at hinv
    linarith
  have h3le : (1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹ ≤ 4 / 3 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℚ) < 3 ^ 1)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 3) h3pos)
    norm_num at hinv
    linarith
  have h3nn : (0 : ℚ) ≤ 1 + ((3 : ℚ) ^ n.factorization 3)⁻¹ := by positivity
  have hprod12 : ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) ≤ 3 / 2 := by
    have hmul := mul_le_mul h2le h3le h3nn (by norm_num : (0 : ℚ) ≤ 9 / 8)
    linarith
  have hrest_nn : (0 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.prod_nonneg fun _ _ => by positivity
  nlinarith only [hrat, hprod12, hrest_nn]

end ProofR1H2R2H1R3H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3.H3 :=
  ProofR1H2R2H1R3H3.h3
