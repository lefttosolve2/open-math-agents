import OMAStatements.S_mo_286594

theorem OMA.solution : type_of% @OMA.S_mo_286594.main := by
  intro n s hs
  classical
  by_contra hcon
  have hdisj : Disjoint s (s.image (fun a => aᶜ)) := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha'
    exact hcon ⟨b, hb, bᶜ, ha, fun i => by simp [Finset.mem_compl]⟩
  have hcard : (s.image (fun a => aᶜ)).card = s.card :=
    Finset.card_image_of_injective _ compl_injective
  have hu := Finset.card_union_add_card_inter s (s.image (fun a => aᶜ))
  rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty, add_zero, hcard] at hu
  have hle : (s ∪ s.image (fun a => aᶜ)).card ≤ 2 ^ n := by
    calc _ ≤ (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_le_univ _
    _ = 2 ^ n := by simp [Finset.card_univ, Fintype.card_finset]
  omega
