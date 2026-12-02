import OMAStatements.S_mo_116686

theorem OMA.solution : type_of% @OMA.S_mo_116686.main := by
  exact fun _ _ => FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable
