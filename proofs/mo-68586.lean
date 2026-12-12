import OMAStatements.S_mo_68586

theorem OMA.solution : type_of% @OMA.S_mo_68586.main := fun _ _ _ m X Y _ _ _ _ h i =>
  letI := TopologicalSpace.metrizableSpaceMetric X
  letI := TopologicalSpace.metrizableSpaceMetric Y
  m X Y h i
