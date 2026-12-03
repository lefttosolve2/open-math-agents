import OMAStatements.S_mo_304469

namespace OMA.P_mo_304469

theorem solution : type_of% @OMA.S_mo_304469.main := by
  intro X _ μ ν φ hmp f
  have hint : (∫ x, f (φ x) ∂μ) = ∫ x, f x ∂ν := hmp.integral_comp' f
  have huniv : μ Set.univ = ν Set.univ := by
    have h1 := hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet
    simpa using h1
  rw [hint, huniv]

end OMA.P_mo_304469

theorem OMA.solution : type_of% @OMA.S_mo_304469.main :=
  OMA.P_mo_304469.solution
