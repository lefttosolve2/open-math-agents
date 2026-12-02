import OMAStatements.S_mo_375068

theorem OMA.solution : type_of% @OMA.S_mo_375068.main := by
  intro C X X' tX tX' hX hX'
  obtain ⟨hCX, hAbsX⟩ := hX
  obtain ⟨hCX', hAbsX'⟩ := hX'
  obtain ⟨e1⟩ := hAbsX X' tX' hCX'
  obtain ⟨e2⟩ := hAbsX' X tX hCX
  exact ⟨e1.symm.trans ((Homeomorph.prodComm X X').trans e2)⟩
