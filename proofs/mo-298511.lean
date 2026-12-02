import OMAStatements.S_mo_298511

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298511.main) := by
  intro h
  obtain ⟨xs, _, _, hxs, _, _, _⟩ := h (-1) 0 1 (by norm_num) (by norm_num)
  have := Real.add_one_le_exp xs
  linarith
