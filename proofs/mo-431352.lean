import OMAStatements.S_mo_431352

open OMA.S_mo_431352 Set Submodule in
theorem OMA.solution : type_of% @OMA.S_mo_431352.main := by
  classical
  intro R G M _ _ _ _ _ _ ρ _ B hB hiB
  constructor
  · rintro ⟨A,hBA,hA,hiA,hsA⟩
    have he : B ∪ (A \ B) = A := by ext x; simp; grind
    have hind : LinearIndepOn R id (B ∪ (A \ B)) := he.symm ▸ hiA
    obtain ⟨_,hiD,hd⟩ := (linearIndepOn_id_union_iff (Set.disjoint_sdiff_right)).mp hind
    refine ⟨span R (A \ B), A \ B, ⟨hd, ?_⟩,?_,hiD,rfl⟩
    · rw [codisjoint_iff, ← span_union, he, hsA]
    · rintro g x ⟨hx,hn⟩
      refine ⟨hA g x hx, fun h => hn ?_⟩
      have h' := hB g⁻¹ _ h
      simpa [← Module.End.mul_apply,← map_mul] using h'
  · rintro ⟨N,C,hcompl,hC,hiC,hsC⟩
    refine ⟨B ∪ C, subset_union_left,?_,?_,?_⟩
    · intro g x hx
      rcases hx with hx|hx
      · exact Or.inl (hB g x hx)
      · exact Or.inr (hC g x hx)
    · have he : B ∪ (C \ B) = B ∪ C := by ext x; simp <;> tauto
      rw [← he]
      apply (linearIndepOn_id_union_iff Set.disjoint_sdiff_right).2
      exact ⟨hiB,hiC.mono Set.sdiff_subset, hcompl.disjoint.mono_right
        (hsC ▸ span_mono (R := R) (Set.sdiff_subset : C \ B ⊆ C))⟩
    · rw [span_union,hsC,hcompl.sup_eq_top]
