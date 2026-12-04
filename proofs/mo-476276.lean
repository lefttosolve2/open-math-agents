import OMAStatements.S_mo_476276

theorem OMA.solution : type_of% @OMA.S_mo_476276.main := by
  intro r k l hl
  refine ⟨fun n B hB hpack => ?_, ?_⟩
  · classical
    have hdisj : (Set.univ : Set (Fin r)).PairwiseDisjoint fun i => (B i).powersetCard l := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro T hTi hTj
      rw [Finset.mem_powersetCard] at hTi hTj
      exact hij (hpack T hTi.2 i j hTi.1 hTj.1)
    have hsub : (Finset.univ.biUnion fun i => (B i).powersetCard l) ⊆
        (Finset.univ : Finset (Fin n)).powersetCard l := by
      intro T hT
      obtain ⟨i, -, hT⟩ := Finset.mem_biUnion.mp hT
      rw [Finset.mem_powersetCard] at hT ⊢
      exact ⟨Finset.subset_univ _, hT.2⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_biUnion (fun i _ j _ hij => hdisj (Set.mem_univ i) (Set.mem_univ j) hij)] at h1
    simp only [Finset.card_powersetCard, hB, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h1
    exact h1
  · refine ⟨fun i => Finset.univ.map ⟨fun a : Fin k => finProdFinEquiv (i, a),
      fun a b h => by simpa using finProdFinEquiv.injective h⟩, fun i => by simp, ?_⟩
    intro T hT i j hi hj
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (hT ▸ hl)
    obtain ⟨a, -, ha⟩ := Finset.mem_map.mp (hi ht)
    obtain ⟨b, -, hb⟩ := Finset.mem_map.mp (hj ht)
    have := finProdFinEquiv.injective (ha.trans hb.symm)
    exact (Prod.ext_iff.mp this).1
