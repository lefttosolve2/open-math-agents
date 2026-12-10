import OMAReductions.R_PartitionParity_zheng_odd_R2_H1_R1_H1_R1
theorem OMA.solution : OMA.R_PartitionParity_zheng_odd_R2_H1_R1_H1_R1.H1 := by
  refine ⟨1, le_refl _, ?_⟩
  rw [Nat.divisors_one, Finset.sum_singleton, if_pos (by norm_num)]
  norm_num [jacobiSym.one_left, Nat.partitionNumber_one]
