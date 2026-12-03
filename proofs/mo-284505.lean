import OMAStatements.S_mo_284505

open MeasureTheory Set
theorem OMA.solution : type_of% @OMA.S_mo_284505.main := by
  norm_num [Measure.dirac_apply', measurableSet_Icc, measurableSet_Ioo, Set.indicator_apply]
