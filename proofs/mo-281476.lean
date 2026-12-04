import OMAStatements.S_mo_281476

theorem OMA.solution : type_of% @OMA.S_mo_281476.main := by
  intro E _ _ _ x
  simp [Submodule.starProjection_bot, Submodule.starProjection_top]
