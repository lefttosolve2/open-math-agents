import OMAStatements.S_arxiv_2112_11170

-- Problem: arxiv-2112.11170
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_11170.main := by
  intro C _ _ _ _ _ _ _ I _ _ X Y Z A B D f g a a' b b' d d' hf hg hfg hA hB
  have o := CategoryTheory.Triangulated.someOctahedron rfl hf hg hfg
  exact I.ext_of_isTriangulatedClosed₂ _ o.mem hA hB
