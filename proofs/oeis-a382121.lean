import OMAStatements.S_oeis_a382121

theorem OMA.solution : type_of% @OMA.S_oeis_a382121.main := by
  first | rfl | norm_num | simp | omega | decide
