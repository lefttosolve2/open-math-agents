import OMAStatements.S_oeis_a340493

open OMA.S_oeis_a340493

private theorem partitionCount_mono : Monotone partitionCount := by
  apply monotone_nat_of_le_succ
  intro n
  apply Fintype.card_le_of_injective (fun p : Nat.Partition n =>
    (show Nat.Partition (n + 1) from
      { parts := 1 ::ₘ p.parts
        parts_pos := by
          intro k hk
          rcases Multiset.mem_cons.mp hk with rfl | hk
          · decide
          · exact p.parts_pos hk
        parts_sum := by rw [Multiset.sum_cons, p.parts_sum, Nat.add_comm] }))
  intro p q h
  exact Nat.Partition.ext ((Multiset.cons_inj_right 1).mp (congrArg Nat.Partition.parts h))

theorem OMA.solution : type_of% @OMA.S_oeis_a340493.main := by
  intro n _
  have hcols : Monotone columnCount := by
    apply monotone_nat_of_le_succ
    intro k
    simp [columnCount, Finset.sum_range_succ]
  have hs : table (n - 1) ⊆ table n := by
    unfold table
    apply Finset.product_subset_product
    · exact Finset.range_mono (partitionCount_mono (Nat.sub_le n 1))
    · exact Finset.range_mono (hcols (Nat.sub_le n 1))
  rw [sectionCells, Finset.card_sdiff_of_subset hs]
  simp [OMA.S_oeis_a340493.sequence, cumulative, table]
