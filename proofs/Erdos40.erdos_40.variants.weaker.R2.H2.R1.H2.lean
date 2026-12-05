import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R2_H2_R1

-- Step Erdos40.erdos_40.variants.weaker.R2.H2.R1.H2: hypothesis H2 of reduction Erdos40.erdos_40.variants.weaker.R2.H2.R1
-- Credit: @ryanchard

theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R2_H2_R1.H2 := by
  intro A N
  rw [id, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Icc]
  tauto
