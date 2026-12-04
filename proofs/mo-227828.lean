import OMAStatements.S_mo_227828

theorem OMA.solution : type_of% @OMA.S_mo_227828.main := by
  intro μ ν hν s hs hμ
  apply MeasureTheory.Measure.MutuallySingular.symm
  exact ⟨s, hs.measurableSet, hs.measure_zero ν, hμ⟩
