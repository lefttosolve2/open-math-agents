import OMAStatements.S_mo_291080

theorem OMA.solution : type_of% @OMA.S_mo_291080.main := by
  first | rfl | (simp; done) | decide | (norm_num; done) | (aesop; done) | (omega; done)
