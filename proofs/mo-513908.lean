import OMAStatements.S_mo_513908

theorem OMA.solution : type_of% @OMA.S_mo_513908.main :=
  fun _ _ _ _ _ _ hT hn => ⟨hT.eigenvectorBasis hn, hT.eigenvalues hn, hT.apply_eigenvectorBasis hn⟩
