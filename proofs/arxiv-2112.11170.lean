import OMAStatements.S_arxiv_2112_11170
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_11170.main := by
  intro C _ _ _ _ _ _ _ I _ _ X Y Z A B D f g a a' b b' d d' hf hg hfg hA hB
  let o := Triangulated.someOctahedron rfl hf hg hfg
  exact I.ext_of_isTriangulatedClosed₂ _ o.mem hA hB
