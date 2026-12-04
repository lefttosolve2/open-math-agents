import OMAStatements.S_mo_239233

theorem OMA.solution : type_of% @OMA.S_mo_239233.main := by
  exact ⟨fun r h => ⟨by linear_combination (1 / 4 : ℝ) * h, by ring⟩, by decide, by decide, by decide⟩
