import OMAStatements.S_mo_308678

theorem OMA.solution : type_of% @OMA.S_mo_308678.main := by
  intro G _ p _ _
  exact card_sylow_modEq_one (p := p) (G := G)
