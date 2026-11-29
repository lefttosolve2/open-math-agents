import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R1.H2.R1
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H2_R1_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H2_R1.H1
  intro M F G b t
  have h : (𝔼 i : Fin M, (F i - b) * G i) = (𝔼 i : Fin M, F i * G i) - b * 𝔼 i : Fin M, G i := by
    first
    | (simp only [sub_mul]; rw [Finset.expect_sub_distrib, Finset.mul_expect])
    | (simp [sub_mul, Finset.expect_sub_distrib, Finset.mul_expect])
    | (simp only [sub_mul, Finset.expect_sub_distrib, ← Finset.mul_expect])
  rw [h]; constructor <;> intro h' <;> linarith

end ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H2_R1.H1 := ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H2_R1_H1.leaf
