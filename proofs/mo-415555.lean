import OMAStatements.S_mo_415555

open MeasureTheory TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_415555.main := by
  intro E _ _ _
  constructor
  · rintro ⟨m, hm⟩
    let := m
    have hid : StronglyMeasurable (id : E → E) :=
      (hm E m (Measure.dirac 0) inferInstance id).mpr measurable_id
    have hu : IsSeparable (Set.univ : Set E) := by simpa using hid.isSeparable_range
    exact isSeparable_univ_iff.mp hu
  · intro h
    refine ⟨borel E, ?_⟩
    let := borel E
    have : BorelSpace E := ⟨rfl⟩
    intro Ω mΩ _ _ X
    let := mΩ
    exact stronglyMeasurable_iff_measurable
