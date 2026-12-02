import OMAStatements.S_mo_100776

theorem OMA.solution : type_of% @OMA.S_mo_100776.main := by
  intro f hf
  exact IsAlgClosed.exists_root f hf.ne'
