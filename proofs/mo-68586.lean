import OMAStatements.S_mo_68586

theorem OMA.solution : type_of% @OMA.S_mo_68586.main := by
  intro I Baire Banach H hMetric X Y tx ty _ _ hH i
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  letI : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  exact hMetric X Y hH i
