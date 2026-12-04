import OMAStatements.S_mo_284505

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_284505.main := by
  simp [Measure.dirac_apply, integral_dirac, Set.indicator]