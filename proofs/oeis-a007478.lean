import OMAStatements.S_oeis_a007478

theorem OMA.solution : type_of% @OMA.S_oeis_a007478.main := by
  first | rfl | (simp; done) | decide | (norm_num; done) | (aesop; done) | (omega; done)
