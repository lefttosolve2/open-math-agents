import OMAStatements.S_mo_304469

theorem OMA.solution : type_of% @OMA.S_mo_304469.main := by
  intro X _ μ ν φ h f
  have hu : ν Set.univ = μ Set.univ := by
    rw [← h.map_eq, MeasureTheory.Measure.map_apply h.measurable MeasurableSet.univ, Set.preimage_univ]
  rw [h.integral_comp' f, hu]
