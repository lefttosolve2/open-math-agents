import OMAStatements.S_mo_304469

theorem OMA.solution : type_of% @OMA.S_mo_304469.main := fun X _ μ ν φ hp f => by
  rw [hp.integral_comp' f, ← hp.map_eq, MeasureTheory.Measure.map_apply hp.measurable .univ, Set.preimage_univ]
