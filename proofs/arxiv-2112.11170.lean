import OMAStatements.S_arxiv_2112_11170

open CategoryTheory CategoryTheory.Pretriangulated in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_11170.main := by
  intro C _ _ _ _ _ _ _ I _ _ X Y Z A B D f g a a' b b' d d' hf hg hfg hA hB
  let oct := Triangulated.someOctahedron rfl hf hg hfg
  have h := I.ext_of_isTriangulatedClosed₂' oct.triangle oct.mem hA hB
  simpa only [Triangulated.Octahedron.triangle, Triangle.mk_obj₂,
    ObjectProperty.isoClosure_eq_self] using h
