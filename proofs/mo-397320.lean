import OMAStatements.S_mo_397320

theorem OMA.solution : type_of% @OMA.S_mo_397320.main := by
  intro V _ G _ htree
  exact htree.card_edgeFinset
