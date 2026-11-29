import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H1.R1.H1.R1
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1_H1_R1.H1
  intro M f
  first
  | rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin,
      Fin.sum_univ_eq_sum_range (fun n => f n) M]
  | simp [Finset.expect_eq_sum_div_card, Fin.sum_univ_eq_sum_range (fun n => f n) M]

end ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1_H1_R1.H1 := ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1.leaf
