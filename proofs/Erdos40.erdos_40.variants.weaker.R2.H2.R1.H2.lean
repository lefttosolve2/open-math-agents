import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R2_H2_R1
-- Step Erdos40.erdos_40.variants.weaker.R2.H2.R1.H2: hypothesis H2 of reduction Erdos40.erdos_40.variants.weaker.R2.H2.R1
-- Credit: @ehsanmok
-- The coercion of (Icc 1 N).filter (· ∈ A) is A ∩ Icc 1 N, and ncard of a coerced Finset is its card.

theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R2_H2_R1.H2 := by
  intro A N
  simp only [id]
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  congr 1
  ext n
  simp only [Set.mem_setOf_eq, Finset.mem_Icc, Set.mem_inter_iff, Set.mem_Icc]
  tauto
