import OMAStatements.S_mo_296902

theorem OMA.solution : type_of% @OMA.S_mo_296902.main := by
  intros
  exact exists_extension_of_le_sublinear _ _ ‹_› ‹_› ‹_›
