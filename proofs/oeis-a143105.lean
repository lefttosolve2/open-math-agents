import OMAStatements.S_oeis_a143105

theorem OMA.solution : type_of% @OMA.S_oeis_a143105.main := by
  first | decide | rfl | simp | norm_num | omega | aesop | tauto
