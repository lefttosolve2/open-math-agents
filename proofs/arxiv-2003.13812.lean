import OMAStatements.S_arxiv_2003_13812
import Mathlib



theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13812.main := by
  intro B _ x y f
  constructor
  · rintro ⟨g, ⟨η⟩, ⟨ε⟩⟩
    refine ⟨g, { unit := η.hom
                 counit := (CategoryTheory.Bicategory.adjointifyCounit η ε).hom
                 left_triangle :=
                   (CategoryTheory.Bicategory.Equivalence.mkOfAdjointifyCounit η ε).left_triangle_hom
                 right_triangle :=
                   (CategoryTheory.Bicategory.Equivalence.mkOfAdjointifyCounit η ε).right_triangle_hom },
      ?_, ?_⟩
    · exact (inferInstance : CategoryTheory.IsIso η.hom)
    · exact (inferInstance :
        CategoryTheory.IsIso (CategoryTheory.Bicategory.adjointifyCounit η ε).hom)
  · rintro ⟨g, adj, hu, hc⟩
    exact ⟨g, ⟨@CategoryTheory.asIso _ _ _ _ adj.unit hu⟩,
      ⟨@CategoryTheory.asIso _ _ _ _ adj.counit hc⟩⟩
