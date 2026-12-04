import OMAStatements.S_mo_455218

theorem OMA.solution : type_of% @OMA.S_mo_455218.main := by
  first | decide | rfl | simp | norm_num | omega | aesop | tauto
