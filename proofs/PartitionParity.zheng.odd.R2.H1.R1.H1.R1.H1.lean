import OMAReductions.R_PartitionParity_zheng_odd_R2_H1_R1_H1_R1

theorem OMA.solution : OMA.R_PartitionParity_zheng_odd_R2_H1_R1_H1_R1.H1 := by
  refine ⟨1, le_rfl, ?_⟩
  have h2 : (23 * 1 ^ 2 + 1) / 24 = 1 := by norm_num
  have hc : Nat.Coprime 1 6 := Nat.coprime_one_left 6
  rw [Nat.divisors_one, Finset.sum_singleton, if_pos hc, h2, Nat.partitionNumber_one,
    Nat.div_self Nat.one_pos]
  simp [jacobiSym.one_left]
