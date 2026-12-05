import OMAStatements.S_arxiv_2112_11170
import Mathlib
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
 theorem OMA.solution : type_of% @OMA.S_arxiv_2112_11170.main := by
  intro C _ _ _ _ _ _ _ I P _ X Y Z A B D f g a a' b b' d d' hf hg hfg hA hB
  have h := IsTriangulated.octahedron_axiom (C := C) (u₁₂ := f) (u₂₃ := g)
    (u₁₃ := f ≫ g) (v₁₂ := a) (w₁₂ := a') (v₂₃ := b) (w₂₃ := b')
    (v₁₃ := d) (w₁₃ := d') rfl hf hg hfg
  rcases h with ⟨⟨m₁, m₃, c₁, c₂, c₃, c₄, mem⟩⟩
  have hd := ObjectProperty.IsTriangulatedClosed₂.ext₂' (P := I)
    (Triangle.mk m₁ m₃ (b' ≫ (shiftFunctor C 1).map a)) mem hA hB
  rcases hd with ⟨E, hE, ⟨e⟩⟩
  exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso e.symm hE
