import OMAStatements.S_mo_436751

theorem OMA.solution : type_of% @OMA.S_mo_436751.main := by
  intro _ _ _ _ hf hg
  exact Function.Embedding.schroeder_bernstein hf hg
