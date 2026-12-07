import OMAStatements.S_mo_85443

theorem OMA.solution : type_of% @OMA.S_mo_85443.main := by
  first | rfl | (simp; done) | decide | (norm_num; done) | (aesop; done) | (omega; done)
