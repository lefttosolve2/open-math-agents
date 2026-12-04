import OMAStatements.S_mo_415555

open MeasureTheory TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_415555.main := by
  intro E _ _ _
  constructor
  · rintro ⟨m,h⟩
    letI : MeasurableSpace E := m
    have hsm : StronglyMeasurable (id : E → E) :=
      (h E m (Measure.dirac 0) inferInstance id).mpr measurable_id
    exact isSeparable_univ_iff.mp (by simpa using hsm.isSeparable_range)
  · intro h
    letI : SeparableSpace E := h
    letI : MeasurableSpace E := borel E
    letI : BorelSpace E := ⟨rfl⟩
    refine ⟨borel E, fun Ω m _ _ X => ?_⟩
    letI : MeasurableSpace Ω := m
    exact stronglyMeasurable_iff_measurable
