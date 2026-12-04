import OMAStatements.S_mo_321898

theorem OMA.solution : type_of% @OMA.S_mo_321898.main := by
  intro _ op _ hdist _
  funext ⟨x, y, z⟩
  dsimp [OMA.S_mo_321898.oneT, OMA.S_mo_321898.T1, OMA.S_mo_321898.T]
  rw [hdist]
