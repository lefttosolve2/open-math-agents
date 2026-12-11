import OMAStatements.S_mo_413591

open OMA.S_mo_413591

theorem OMA.solution : type_of% @OMA.S_mo_413591.main := by
  intro C D _ _ fStar fSharp adj ι
  have := adj.rightAdjoint_preservesLimits
  exact CategoryTheory.Limits.PreservesLimitsOfSize.preservesLimitsOfShape
