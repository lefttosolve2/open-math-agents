import OMAStatements.S_mo_57440

theorem OMA.solution : type_of% @OMA.S_mo_57440.main := by
  classical
  intro q
  constructor
  · intro S h
    have H : (S.image Prod.fst = Finset.univ) ∨ (S.image Prod.snd = Finset.univ) := by
      by_contra hn
      have hnF : S.image Prod.fst ≠ Finset.univ := fun hF => hn (Or.inl hF)
      have hnS : S.image Prod.snd ≠ Finset.univ := fun hS => hn (Or.inr hS)
      have missing (T : Finset (Fin q)) (hT : T ≠ Finset.univ) :
          ∃ i, i ∉ T := by
        apply not_forall.mp
        intro h'
        apply hT
        ext i
        simp [h' i]
      obtain ⟨i, hi⟩ := missing _ hnF
      obtain ⟨j, hj⟩ := missing _ hnS
      obtain ⟨y, hy, he | he⟩ := h (i, j)
      · exact hi (Finset.mem_image.mpr ⟨y, hy, he.symm⟩)
      · exact hj (Finset.mem_image.mpr ⟨y, hy, he.symm⟩)
    rcases H with H | H
    · have hc := Finset.card_image_le (s := S) (f := Prod.fst)
      simpa [H] using hc
    · have hc := Finset.card_image_le (s := S) (f := Prod.snd)
      simpa [H] using hc
  · let f : Fin q → Fin q × Fin q := fun i => (i, i)
    have hf : Function.Injective f := fun _ _ h => congrArg Prod.fst h
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · simp [Finset.card_image_of_injective _ hf]
    · intro x
      exact ⟨f x.1, Finset.mem_image.mpr ⟨x.1, Finset.mem_univ _, rfl⟩, Or.inl rfl⟩
