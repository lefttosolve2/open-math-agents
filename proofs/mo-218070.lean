import OMAStatements.S_mo_218070

-- Problem: mo-218070
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_218070.main := by
  intro s k m ell h1 h2 p hdist hblocks hint
  constructor
  · have hinj : Function.Injective p := by
      intro i j hij
      by_contra hne
      exact hdist i j hne (by rw [hij])
    have h := Fintype.card_le_of_injective p hinj
    simpa using h
  · let T : Fin m × Fin k → Finset (Finset (Fin (s * k))) := fun q =>
      Finset.powersetCard (ell + 1) (Finset.univ.filter fun x => p q.1 x = q.2)
    have hdisj : ∀ q ∈ (Finset.univ : Finset (Fin m × Fin k)),
        ∀ q' ∈ (Finset.univ : Finset (Fin m × Fin k)), q ≠ q' → Disjoint (T q) (T q') := by
      rintro ⟨i, a⟩ - ⟨j, b⟩ - hne
      rw [Finset.disjoint_left]
      intro S hS hS'
      have hS1 : S ∈ Finset.powersetCard (ell + 1) (Finset.univ.filter fun x => p i x = a) := hS
      have hS2 : S ∈ Finset.powersetCard (ell + 1) (Finset.univ.filter fun x => p j x = b) := hS'
      obtain ⟨hSa, hSc⟩ := Finset.mem_powersetCard.1 hS1
      obtain ⟨hSb, -⟩ := Finset.mem_powersetCard.1 hS2
      by_cases hij : i = j
      · subst hij
        have hpos : 0 < S.card := by omega
        obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
        have e1 : p i x = a := (Finset.mem_filter.1 (hSa hx)).2
        have e2 : p i x = b := (Finset.mem_filter.1 (hSb hx)).2
        apply hne
        rw [← e1, ← e2]
      · have hsub : S ⊆ Finset.univ.filter (fun x => p i x = a ∧ p j x = b) := by
          intro x hx
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 (hSa hx)).2,
            (Finset.mem_filter.1 (hSb hx)).2⟩
        have hc1 := Finset.card_le_card hsub
        have hc2 := hint i j hij a b
        omega
    have hcard : (Finset.univ.biUnion T).card = m * k * s.choose (ell + 1) := by
      rw [Finset.card_biUnion hdisj]
      have hT : ∀ q ∈ (Finset.univ : Finset (Fin m × Fin k)), (T q).card = s.choose (ell + 1) := by
        rintro ⟨i, a⟩ -
        show (Finset.powersetCard (ell + 1) (Finset.univ.filter fun x => p i x = a)).card = _
        rw [Finset.card_powersetCard, hblocks i a]
      rw [Finset.sum_congr rfl hT, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
    have hsub : Finset.univ.biUnion T ⊆
        Finset.powersetCard (ell + 1) (Finset.univ : Finset (Fin (s * k))) := by
      intro S hS
      obtain ⟨q, -, hq⟩ := Finset.mem_biUnion.1 hS
      have hq1 : S ∈ Finset.powersetCard (ell + 1) (Finset.univ.filter fun x => p q.1 x = q.2) := hq
      exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (Finset.mem_powersetCard.1 hq1).2⟩
    have hfin := Finset.card_le_card hsub
    rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hfin
    exact hfin
