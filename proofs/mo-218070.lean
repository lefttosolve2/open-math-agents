import OMAStatements.S_mo_218070

namespace OMA.P_mo_218070

open OMA.S_mo_218070

theorem solution : type_of% @OMA.S_mo_218070.main := by
  intro s k m ell _ _ p hdistinct hblocks hinter
  constructor
  · have hinj : Function.Injective p := by
      intro i j hij
      by_contra hne
      apply hdistinct i j hne
      rw [hij]
    have hle := Fintype.card_le_of_injective p hinj
    simpa [Fintype.card_fun, Fintype.card_fin] using hle
  · let B : Fin m → Fin k → Finset (Fin (s * k)) :=
      fun i a => Finset.univ.filter fun x => p i x = a
    let F : Fin m × Fin k → Finset (Finset (Fin (s * k))) :=
      fun ia => (B ia.1 ia.2).powersetCard (ell + 1)
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m × Fin k)) F := by
      intro ⟨i, a⟩ _ ⟨j, b⟩ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      rw [Finset.mem_powersetCard] at hT1 hT2
      by_cases hij : i = j
      · subst hij
        have hab : a ≠ b := fun h => hne (by rw [h])
        have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨x, hx⟩ := hTne
        have h1 : p i x = a := (Finset.mem_filter.mp (hT1.1 hx)).2
        have h2 : p i x = b := (Finset.mem_filter.mp (hT2.1 hx)).2
        exact hab (h1.symm.trans h2)
      · have hsub : T ⊆ Finset.univ.filter fun x => p i x = a ∧ p j x = b := by
          intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
            (Finset.mem_filter.mp (hT1.1 hx)).2, (Finset.mem_filter.mp (hT2.1 hx)).2⟩
        have hle1 : T.card ≤ (Finset.univ.filter fun x => p i x = a ∧ p j x = b).card :=
          Finset.card_le_card hsub
        have hle2 := hinter i j hij a b
        omega
    have hsub_all : Finset.univ.biUnion F ⊆
        (Finset.univ : Finset (Fin (s * k))).powersetCard (ell + 1) := by
      intro T hT
      rcases Finset.mem_biUnion.mp hT with ⟨ia, _, hTia⟩
      rw [Finset.mem_powersetCard] at hTia ⊢
      exact ⟨Finset.subset_univ T, hTia.2⟩
    have hcard_union : (Finset.univ.biUnion F).card = m * k * s.choose (ell + 1) := by
      rw [Finset.card_biUnion hdisj]
      have hterm : ∀ ia : Fin m × Fin k, (F ia).card = s.choose (ell + 1) := by
        rintro ⟨i, a⟩
        simp [F, B, Finset.card_powersetCard, hblocks i a]
      simp [hterm, mul_assoc]
    calc m * k * s.choose (ell + 1)
        = (Finset.univ.biUnion F).card := hcard_union.symm
      _ ≤ ((Finset.univ : Finset (Fin (s * k))).powersetCard (ell + 1)).card :=
          Finset.card_le_card hsub_all
      _ = (s * k).choose (ell + 1) := by simp [Finset.card_powersetCard]

end OMA.P_mo_218070

theorem OMA.solution : type_of% @OMA.S_mo_218070.main :=
  OMA.P_mo_218070.solution
