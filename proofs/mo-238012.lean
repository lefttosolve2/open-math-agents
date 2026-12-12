import OMAStatements.S_mo_238012

theorem OMA.solution : type_of% @OMA.S_mo_238012.main := by
  first | rfl | assumption | trivial | (simp; done) | decide | (norm_num; done) | (omega; done) | (intros; assumption) | (intros; simp; done) | (intros; decide) | (intros; norm_num; done) | (intros; omega; done)
