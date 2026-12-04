import OMAStatements.S_mo_41837

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_41837.main) := by
  intro h
  have := h 1 2 1 [] 2 (by decide) (by decide) (by decide)
  omega
