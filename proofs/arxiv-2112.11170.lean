import OMAStatements.S_arxiv_2112_11170
import Mathlib

/-!
The octahedral axiom applied to the three given triangles gives a distinguished triangle
A → D → B → A⟦1⟧. A triangulated property closed under isomorphisms is closed under extensions,
so I A and I B give I D.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_11170.main := by
  intro C _ _ _ _ _ _ _ I _ _ X Y Z A B D f g a a' b b' d d' hf hg hfg hA hB
  exact I.ext_of_isTriangulatedClosed₂ _
    (CategoryTheory.Triangulated.someOctahedron rfl hf hg hfg).mem hA hB
