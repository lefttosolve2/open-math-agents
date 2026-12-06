import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R2_H1_R1

/-! The filtered finset `{n ∈ [1, N] | n ∈ B}`, viewed as a set, is exactly `B ∩ [1, N]`,
so their cardinalities agree. -/

theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R2_H1_R1.H2 := by
  intro B N
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  first
  | (simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_Icc, Set.mem_setOf_eq,
      Set.mem_inter_iff, Set.mem_Icc, Set.mem_sep_iff]; tauto)
  | (simp; tauto)
  | simp [and_comm]
