import OMAReductions.R_Erdos28_erdos_28_R3_H2_R1

open AdditiveCombinatorics

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R3_H2_R1.H1 := by
  classical
  intro A F n
  let L := F.image (fun a => (a, n - a))
  let R := F.image (fun b => (n - b, b))
  have cost : (L ∪ R).card ≤ 2 * F.card := by
    rw [two_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  generalize hD : A ∪ (F : Set ℕ) = D
  rw [sumRep_def, sumRep_def]
  refine le_trans ?_ (Nat.add_le_add_left cost _)
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  rintro ⟨a, b⟩ hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hab, ha, hb⟩ := hp
  have e : a + b = n := by simpa using hab
  apply Finset.mem_union.mpr
  rw [← hD] at ha hb
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · exact Or.inl (Finset.mem_filter.mpr ⟨hab, ha, hb⟩)
    · exact Or.inr (Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨b, hb, Prod.ext (by dsimp; omega) rfl⟩)))
  · exact Or.inr (Finset.mem_union.mpr (Or.inl
      (Finset.mem_image.mpr ⟨a, ha, Prod.ext rfl (by dsimp; omega)⟩)))
