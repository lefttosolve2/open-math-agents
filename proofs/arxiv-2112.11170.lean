import OMAStatements.S_arxiv_2112_11170
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_11170.main := by
  intro C _ _ _ _ _ _ _ I _ _ X Y Z A B D f g a a' b b' d d' hf hg hfg hA hB
  -- The octahedron axiom gives a distinguished triangle A -> D -> B -> A[1].
  let o := Triangulated.someOctahedron rfl hf hg hfg
  exact I.ext_of_isTriangulatedClosed₂ _ o.mem hA hB
