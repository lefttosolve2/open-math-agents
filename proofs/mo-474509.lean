import OMAStatements.S_mo_474509

theorem OMA.solution : type_of% @OMA.S_mo_474509.main :=
  fun _ _ _ _ hf hg => Function.Embedding.schroeder_bernstein hf hg
