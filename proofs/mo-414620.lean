import OMAStatements.S_mo_414620

 theorem OMA.solution : type_of% @OMA.S_mo_414620.main := by
  intro μ ν inst a hμ habs
  have hzero := habs hμ
  rw [MeasureTheory.Measure.map_const] at hzero
  simp at hzero