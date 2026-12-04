import OMAStatements.S_arxiv_2105_04147

open OMA.S_arxiv_2105_04147

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_04147.main := by
  classical
  intro ℓ F hF i hi
  clear hF hi
  have hdisjoint (s t : Set (List Bool)) :
      Disjoint (addBit false s) (addBit true t) := by
    rw [Set.disjoint_left]
    rintro _ ⟨xs, _, rfl⟩ ⟨ys, _, h⟩
    cases h
  have hmono {s t : Set (List Bool)} (h : s ⊆ t) :
      addBit false s ⊆ addBit false t := Set.image_mono h
  induction i with
  | zero =>
      simp only [partialWeights]
      split_ifs <;> simp [Set.disjoint_left]
  | succ i ih =>
      have hstep : partialWeights ℓ F (i + 1) =
          (let (bb, ab, ba) := partialWeights ℓ F i
           (addBit true (if sameClass (F i).1 (F i).2 then ab ∪ ba else bb),
             addBit false (if sameClass (F (i + 1)).1 (F i).1 then ab else ba ∪ bb),
             addBit false (if sameClass (F (i + 1)).2 (F i).2 then ba else ab ∪ bb))) := rfl
      rw [hstep]
      generalize partialWeights ℓ F i = w at ih ⊢
      rcases w with ⟨bb, ab, ba⟩
      refine ⟨hdisjoint _ _, hdisjoint _ _, ?_⟩
      split_ifs
      · exact ih.2.2.imp hmono hmono
      · exact Or.inl (hmono Set.subset_union_left)
      · exact Or.inr (hmono Set.subset_union_left)
      · exact ih.2.2.elim
          (fun h => Or.inr (hmono (Set.union_subset_union_left bb h)))
          (fun h => Or.inl (hmono (Set.union_subset_union_left bb h)))
