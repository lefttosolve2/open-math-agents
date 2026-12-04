import OMAStatements.S_mo_304469

theorem OMA.solution : type_of% @OMA.S_mo_304469.main := by
  intro X _ μ ν φ hφ f
  rw [← hφ.map_eq, φ.measurableEmbedding.integral_map,
    MeasureTheory.Measure.map_apply hφ.measurable MeasurableSet.univ, Set.preimage_univ]
