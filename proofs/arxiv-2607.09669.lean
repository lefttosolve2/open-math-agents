import OMAStatements.S_arxiv_2607_09669

/- An additive map between ℚ-modules commutes with rational scalars (Mathlib's map_rat_smul). -/

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_09669.main := by
  intro V W _ _ _ _ f q x
  exact map_rat_smul f q x
