import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H1_R2
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R1.H1.R2.H1

Credit: @DPS0340
-/

namespace W15P_variantslowerR1H2R1H1R3H1R1H1R2H1

open scoped BigOperators

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H1_R2.H1 := by
  intro M F G b t
  have hlin : (𝔼 i : Fin M, (F i - b) * G i) = (𝔼 i : Fin M, F i * G i) - b * (𝔼 i : Fin M, G i) := by
    simp only [Finset.expect_eq_sum_div_card, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [hlin]
  constructor <;> intro h <;> linarith

end W15P_variantslowerR1H2R1H1R3H1R1H1R2H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H1_R2.H1 :=
  W15P_variantslowerR1H2R1H1R3H1R1H1R2H1.sol
