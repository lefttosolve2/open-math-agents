import OMAStatements.S_arxiv_2002_08737

open OMA.S_arxiv_2002_08737

-- Isomorphic algebras have equal finite generating-set cardinalities.
theorem OMA.solution : type_of% @OMA.S_arxiv_2002_08737.main := by
  intro K A B _ _ _ _ _ e
  classical
  apply Set.ext
  intro n
  constructor
  · rintro ⟨S, hgen, hsize⟩
    refine ⟨S.image e, ?_, ?_⟩
    · rw [Finset.coe_image]
      change Algebra.adjoin K ((e.toAlgHom : A →ₐ[K] B) '' (S : Set A)) = ⊤
      rw [Algebra.adjoin_image, hgen, Algebra.map_top]
      exact (AlgHom.range_eq_top _).mpr e.surjective
    · simpa [Finset.card_image_of_injective _ e.injective] using hsize
  · rintro ⟨S, hgen, hsize⟩
    refine ⟨S.image e.symm, ?_, ?_⟩
    · rw [Finset.coe_image]
      change Algebra.adjoin K ((e.symm.toAlgHom : B →ₐ[K] A) '' (S : Set B)) = ⊤
      rw [Algebra.adjoin_image, hgen, Algebra.map_top]
      exact (AlgHom.range_eq_top _).mpr e.symm.surjective
    · simpa [Finset.card_image_of_injective _ e.symm.injective] using hsize

