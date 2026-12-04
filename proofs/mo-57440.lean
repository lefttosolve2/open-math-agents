import OMAStatements.S_mo_57440

theorem OMA.solution : type_of% @OMA.S_mo_57440.main := by
  intro q
  refine ⟨fun S hS => ?_, ?_⟩
  · by_contra hlt
    push_neg at hlt
    have h1 : (S.image Prod.fst).card < q := lt_of_le_of_lt Finset.card_image_le hlt
    have h2 : (S.image Prod.snd).card < q := lt_of_le_of_lt Finset.card_image_le hlt
    obtain ⟨r, hr⟩ : ∃ r : Fin q, r ∉ S.image Prod.fst := by
      by_contra hc
      push_neg at hc
      have : (Finset.univ : Finset (Fin q)) ⊆ S.image Prod.fst := fun x _ => hc x
      have := Finset.card_le_card this
      simp at this
      omega
    obtain ⟨c, hc⟩ : ∃ c : Fin q, c ∉ S.image Prod.snd := by
      by_contra hc
      push_neg at hc
      have : (Finset.univ : Finset (Fin q)) ⊆ S.image Prod.snd := fun x _ => hc x
      have := Finset.card_le_card this
      simp at this
      omega
    obtain ⟨y, hy, hxy⟩ := hS (r, c)
    rcases hxy with h | h
    · exact hr (Finset.mem_image.2 ⟨y, hy, h.symm⟩)
    · exact hc (Finset.mem_image.2 ⟨y, hy, h.symm⟩)
  · refine ⟨Finset.univ.image (fun i : Fin q => (i, i)), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun a b h => by simpa using congrArg Prod.fst h)]
      simp
    · intro x
      exact ⟨(x.1, x.1), Finset.mem_image.2 ⟨x.1, Finset.mem_univ _, rfl⟩, Or.inl rfl⟩
