import OMAStatements.S_arxiv_2002_08737

open OMA.S_arxiv_2002_08737

private theorem generatingSizes_le {K A B : Type*} [CommSemiring K] [Semiring A]
    [Semiring B] [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) :
    generatingSizes K A ⊆ generatingSizes K B := by
  rintro n ⟨S, hS, hn⟩
  refine ⟨S.map e.toEquiv.toEmbedding, ?_, by simpa using hn⟩
  rw [Finset.coe_map]
  change Algebra.adjoin K (e.toAlgHom '' (S : Set A)) = ⊤
  rw [Algebra.adjoin_image, hS, Algebra.map_top]
  exact (AlgHom.range_eq_top _).2 e.surjective

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_08737.main := by
  intro K A B _ _ _ _ _ e
  exact Set.Subset.antisymm (generatingSizes_le e) (generatingSizes_le e.symm)
