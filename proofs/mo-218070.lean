import OMAStatements.S_mo_218070

theorem OMA.solution : type_of% @OMA.S_mo_218070.main := by
  intro s k m ell hell _ p hdist hblocks hinter
  constructor
  · have hinj : Function.Injective p := by
      intro i j hij
      by_contra hne
      exact hdist i j hne (by rw [hij])
    have := Fintype.card_le_of_injective p hinj
    simpa [Fintype.card_fun, Fintype.card_fin] using this
  · classical
    let block : Fin m × Fin k → Finset (Fin (s * k)) := fun ia =>
      (Finset.univ : Finset (Fin (s * k))).filter fun x => p ia.1 x = ia.2
    let D := (Finset.univ : Finset (Fin m × Fin k)).sigma fun ia => (block ia).powersetCard (ell + 1)
    have hD : D.card = m * k * s.choose (ell + 1) := by
      simp only [D, Finset.card_sigma, Finset.card_powersetCard]
      have : ∀ ia : Fin m × Fin k, (block ia).card = s := fun ia => hblocks ia.1 ia.2
      simp [this, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hT : ((Finset.univ : Finset (Fin (s * k))).powersetCard (ell + 1)).card =
        (s * k).choose (ell + 1) := by
      simp [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [← hD, ← hT]
    apply Finset.card_le_card_of_injOn (fun x => x.2)
    · intro x hx
      simp only [D, Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard] at hx
      simp only [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hx.2.2⟩
    · rintro ⟨⟨i, a⟩, T⟩ hx ⟨⟨j, b⟩, T'⟩ hy hTT
      simp only at hTT
      subst hTT
      simp only [D, Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard, block,
        Finset.mem_univ, true_and] at hx hy
      obtain ⟨hsub1, hcard⟩ := hx
      obtain ⟨hsub2, _⟩ := hy
      have hne : T.Nonempty := by
        rw [← Finset.card_pos, hcard]; omega
      obtain ⟨x0, hx0⟩ := hne
      have ha : p i x0 = a := by have := hsub1 hx0; simpa using this
      have hb : p j x0 = b := by have := hsub2 hx0; simpa using this
      by_cases hij : i = j
      · subst hij
        have : a = b := ha.symm.trans hb
        subst this
        rfl
      · exfalso
        have hle := hinter i j hij a b
        have hsub : T ⊆ (Finset.univ : Finset (Fin (s * k))).filter
            (fun x => p i x = a ∧ p j x = b) := by
          intro x hx
          have h1 := hsub1 hx
          have h2 := hsub2 hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 ⊢
          exact ⟨h1, h2⟩
        have := Finset.card_le_card hsub
        omega
