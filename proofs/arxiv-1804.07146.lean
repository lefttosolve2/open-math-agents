import OMAStatements.S_arxiv_1804_07146

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_07146.main := by
  intro G _ k ℓ g
  classical
  let f : Fin k ⊕ Fin k → G := Sum.elim g (fun j => (g j)⁻¹)
  let F : Sym (Fin k ⊕ Fin k) ℓ → G := fun s => ((s : Multiset (Fin k ⊕ Fin k)).map f).prod
  have hsub : OMA.S_arxiv_1804_07146.wordProducts g ℓ ⊆ (Finset.univ : Finset (Sym (Fin k ⊕ Fin k) ℓ)).image F := by
    intro x hx
    unfold OMA.S_arxiv_1804_07146.wordProducts at hx
    rw [Finset.mem_image] at hx ⊢
    obtain ⟨w, -, rfl⟩ := hx
    refine ⟨⟨(Finset.univ : Finset (Fin ℓ)).val.map w, by simp⟩, Finset.mem_univ _, ?_⟩
    show (Multiset.map f (Multiset.map w Finset.univ.val)).prod = _
    rw [Multiset.map_map, Finset.prod_eq_multiset_prod]
    rfl
  calc (OMA.S_arxiv_1804_07146.wordProducts g ℓ).card
      ≤ ((Finset.univ : Finset (Sym (Fin k ⊕ Fin k) ℓ)).image F).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Sym (Fin k ⊕ Fin k) ℓ)).card := Finset.card_image_le
    _ = (2 * k + ℓ - 1).choose ℓ := by
      rw [Finset.card_univ, Sym.card_sym_eq_multichoose, Nat.multichoose_eq]
      simp [two_mul]
