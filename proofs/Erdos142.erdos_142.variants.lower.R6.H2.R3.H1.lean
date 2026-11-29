import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R3

-- Step Erdos142.erdos_142.variants.lower.R6.H2.R3.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R6.H2.R3
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R6_H2_R3_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3.H1
  intro d hd h0 hs
  exact (summable_condensed_iff_of_nonneg h0 (fun m n _ hmn => hd hmn)).mp hs

end ODStep_Erdos142_erdos_142_variants_lower_R6_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3.H1 := ODStep_Erdos142_erdos_142_variants_lower_R6_H2_R3_H1.leaf
