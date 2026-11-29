import OMAReductions.R_Erdos142_erdos_142_variants_lower_R20
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R20.H3 := by
  intro N
  refine csSup_le' ?_
  rintro _ ⟨S, -, h, rfl⟩
  by_contra! c
  have := h _ (Set.pair_subset (S.min'_mem _) (S.max'_mem _))
    (Nat.isAPOfLength_pair (S.min'_lt_max'_of_card c))
  norm_num at this
