import OMAStatements.S_mo_375068

theorem OMA.solution : type_of% @OMA.S_mo_375068.main := by
  intro C X X' _ _ hX hX'
  obtain ⟨e1⟩ := hX.2 X' inferInstance hX'.1
  obtain ⟨e2⟩ := hX'.2 X inferInstance hX.1
  exact ⟨e1.symm.trans ((Homeomorph.prodComm X X').trans e2)⟩
