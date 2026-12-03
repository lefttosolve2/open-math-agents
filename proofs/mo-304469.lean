import OMAStatements.S_mo_304469

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_304469.main := by
  intro X _ μ ν φ h f
  have hm : μ Set.univ = ν Set.univ := by
    rw [← h.map_eq, Measure.map_apply φ.measurable MeasurableSet.univ, Set.preimage_univ]
  rw [h.integral_comp' f, hm]
