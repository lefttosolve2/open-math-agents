import OMAStatements.S_mo_218070

open OMA.S_mo_218070

namespace OMA.P_mo_218070
end OMA.P_mo_218070

theorem OMA.solution : type_of% @OMA.S_mo_218070.main := by
  intro s k m ell h1 h2 p hdist hblocks hint
  classical
  constructor
  · have hinj : Function.Injective p := by
      intro i j hij
      by_contra hne
      exact hdist i j hne (by rw [hij])
    have := Fintype.card_le_of_injective p hinj
    simpa using this
  · have hdisj : ((Finset.univ : Finset (Fin m × Fin k)) : Set (Fin m × Fin k)).PairwiseDisjoint
        (fun q => (((Finset.univ : Finset (Fin (s * k))).filter
          fun x => p q.1 x = q.2)).powersetCard (ell + 1)) := by
      rintro ⟨i, a⟩ - ⟨j, b⟩ - hne
      rw [Function.onFun, Finset.disjoint_left]
      intro T hT1 hT2
      rw [Finset.mem_powersetCard] at hT1 hT2
      by_cases hij : i = j
      · subst hij
        have hTne : T.Nonempty := by
          rw [← Finset.card_pos]; omega
        obtain ⟨x, hx⟩ := hTne
        have e1 : p i x = a := (Finset.mem_filter.mp (hT1.1 hx)).2
        have e2 : p i x = b := (Finset.mem_filter.mp (hT2.1 hx)).2
        exact hne (by rw [show a = b from e1.symm.trans e2])
      · have hsub : T ⊆ (Finset.univ : Finset (Fin (s * k))).filter
            (fun x => p i x = a ∧ p j x = b) := by
          intro x hx
          have e1 : p i x = a := (Finset.mem_filter.mp (hT1.1 hx)).2
          have e2 : p j x = b := (Finset.mem_filter.mp (hT2.1 hx)).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e1, e2⟩
        have c1 := Finset.card_le_card hsub
        have c2 := hint i j hij a b
        omega
    have hcard := Finset.card_biUnion hdisj
    have hle : ((Finset.univ : Finset (Fin m × Fin k)).biUnion
        (fun q => (((Finset.univ : Finset (Fin (s * k))).filter
          fun x => p q.1 x = q.2)).powersetCard (ell + 1))) ⊆
        (Finset.univ : Finset (Fin (s * k))).powersetCard (ell + 1) := by
      intro T hT
      rw [Finset.mem_biUnion] at hT
      obtain ⟨q, -, hq⟩ := hT
      rw [Finset.mem_powersetCard] at hq ⊢
      exact ⟨Finset.subset_univ _, hq.2⟩
    have h3 := Finset.card_le_card hle
    rw [hcard, Finset.card_powersetCard] at h3
    have h4 : ∀ q ∈ (Finset.univ : Finset (Fin m × Fin k)),
        ((((Finset.univ : Finset (Fin (s * k))).filter
          fun x => p q.1 x = q.2)).powersetCard (ell + 1)).card = s.choose (ell + 1) := by
      intro q _
      rw [Finset.card_powersetCard, hblocks q.1 q.2]
    rw [Finset.sum_congr rfl h4] at h3
    simpa [mul_assoc] using h3
