import OMAStatements.S_mo_261176

theorem OMA.solution : type_of% @OMA.S_mo_261176.main := by
  intro f hf hmono
  exact MeasureTheory.lintegral_iSup hf hmono
