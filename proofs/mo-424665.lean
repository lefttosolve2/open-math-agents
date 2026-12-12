import OMAStatements.S_mo_424665

theorem OMA.solution : type_of% @OMA.S_mo_424665.main := by
  first | rfl | (simp; done) | decide | (norm_num; done) | (aesop; done) | (omega; done)
