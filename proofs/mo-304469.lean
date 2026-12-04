import OMAStatements.S_mo_304469

theorem OMA.solution : type_of% @OMA.S_mo_304469.main := by
  intro X _ μ ν φ hmp f
  have hint : (∫ x, f (φ x) ∂μ) = ∫ x, f x ∂ν :=
    hmp.integral_comp' f
  have hmeas : μ Set.univ = ν Set.univ := by
    have := hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet
    simpa using this
  rw [hint, hmeas]
