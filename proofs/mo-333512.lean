import OMAStatements.S_mo_333512

theorem OMA.solution : type_of% @OMA.S_mo_333512.main := by
  intro n ι s closed disjoint
  have positive : Set.Countable {i | 0 < MeasureTheory.volume (s i)} :=
    MeasureTheory.Measure.countable_meas_pos_of_disjoint_iUnion
      (μ := MeasureTheory.volume) (fun i => (closed i).measurableSet) disjoint
  refine ⟨positive, ?_⟩
  intro uncountable null
  apply uncountable
  refine (positive.union null).mono ?_
  intro i _
  by_cases h : MeasureTheory.volume (s i) = 0
  · exact Or.inr h
  · exact Or.inl (pos_iff_ne_zero.mpr h)
