import OMAStatements.S_mo_321898

theorem OMA.solution : type_of% @OMA.S_mo_321898.main := by
  intro X op opInv h _
  funext q
  obtain ⟨a, b, c⟩ := q
  simp only [Function.comp_apply, OMA.S_mo_321898.oneT, OMA.S_mo_321898.T1, OMA.S_mo_321898.T]
  rw [h]
