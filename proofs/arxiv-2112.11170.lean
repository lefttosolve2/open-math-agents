import OMAStatements.S_arxiv_2112_11170

namespace OMA.P_arxiv_2112_11170

open OMA.S_arxiv_2112_11170 CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

theorem solution : type_of% @OMA.S_arxiv_2112_11170.main := by
  intro C _ _ _ _ _ _ _ I _ _ X Y Z A B D f g a a' b b' d d' hf hg hfg hA hB
  obtain ⟨O⟩ := IsTriangulated.octahedron_axiom (rfl : f ≫ g = f ≫ g) hf hg hfg
  obtain ⟨Y, hY, ⟨e⟩⟩ := CategoryTheory.ObjectProperty.IsTriangulatedClosed₂.ext₂' _ O.mem hA hB
  exact I.prop_of_iso e.symm hY

end OMA.P_arxiv_2112_11170

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_11170.main :=
  OMA.P_arxiv_2112_11170.solution
