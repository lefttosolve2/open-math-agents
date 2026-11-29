import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R3

-- Step Erdos142.erdos_142.variants.lower.R6.H2.R3.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R6.H2.R3
-- Credit: @zanperko
-- Cauchy condensation test.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3.H1 := by
  intro d hanti hnn hs
  exact (summable_condensed_iff_of_nonneg hnn (fun m n _ hmn => hanti hmn)).mp hs
