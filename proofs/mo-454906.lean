import OMAStatements.S_mo_454906

theorem OMA.solution : type_of% @OMA.S_mo_454906.main := fun Ω _ ℱ σ τ hσ hτ => by
  simpa [Set.compl_ofPred] using (hτ.measurableSet_stopping_time_le hσ).compl
