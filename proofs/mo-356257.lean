import OMAStatements.S_mo_356257

theorem OMA.solution : type_of% @OMA.S_mo_356257.main := by
  first | rfl | (simp; done) | decide | (norm_num; done) | (aesop; done) | (omega; done)
