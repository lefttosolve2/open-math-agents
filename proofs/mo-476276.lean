import OMAStatements.S_mo_476276

theorem OMA.solution : type_of% @OMA.S_mo_476276.main := by
  intro r k l hl
  constructor
  · intro n B hB hT
    have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin r)), ∀ j ∈ (Finset.univ : Finset (Fin r)),
        i ≠ j → Disjoint ((B i).powersetCard l) ((B j).powersetCard l) := by
      intro i _ j _ hij
      rw [Finset.disjoint_left]
      intro T hTi hTj
      rw [Finset.mem_powersetCard] at hTi hTj
      exact hij (hT T hTi.2 i j hTi.1 hTj.1)
    have hsub : (Finset.univ.biUnion fun i => (B i).powersetCard l) ⊆
        (Finset.univ : Finset (Fin n)).powersetCard l := by
      intro T hT'
      simp only [Finset.mem_biUnion, Finset.mem_powersetCard] at hT' ⊢
      obtain ⟨i, _, _, h2⟩ := hT'
      exact ⟨Finset.subset_univ _, h2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin] at this
    simpa only [Finset.card_powersetCard, hB, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] using this
  · refine ⟨fun i => Finset.univ.image (fun j : Fin k => finProdFinEquiv (i, j)), fun i => ?_,
      fun T hT i j hi hj => ?_⟩
    · rw [Finset.card_image_of_injective _ (fun a b h => by
        simpa using finProdFinEquiv.injective h)]
      simp
    · obtain ⟨t, ht⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
      have h1 := hi ht
      have h2 := hj ht
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := h2
      have := finProdFinEquiv.injective (hb.trans ha.symm)
      exact (congrArg Prod.fst this).symm
