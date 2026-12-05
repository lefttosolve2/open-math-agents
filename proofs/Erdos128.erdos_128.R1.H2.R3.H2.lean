import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3

-- Step Erdos128.erdos_128.R1.H2.R3.H2: hypothesis H2 of reduction Erdos128.erdos_128.R1.H2.R3
-- Credit: @ryanchard

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R3.H2 := by
  intro V _ _ G _ S
  classical
  -- handshake lemma in the induced graph, then identify induced degrees with filtered counts
  have h := (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges
  rw [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card'] at h
  rw [← h]
  rw [← Finset.sum_coe_sort S]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ ?_
  rintro ⟨v, hv⟩
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun w => ⟨w.1.1, Finset.mem_filter.2 ⟨w.1.2, w.2⟩⟩
      invFun := fun w => ⟨⟨w.1, (Finset.mem_filter.1 w.2).1⟩, by
        simpa using (Finset.mem_filter.1 w.2).2⟩
      left_inv := fun w => rfl
      right_inv := fun w => rfl }
