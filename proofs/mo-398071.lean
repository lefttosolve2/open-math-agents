import OMAStatements.S_mo_398071

theorem OMA.solution : type_of% @OMA.S_mo_398071.main := by
  intro m n
  funext z
  simp [zpow_add]
