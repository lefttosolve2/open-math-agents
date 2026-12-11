import OMAStatements.S_mo_413591

open OMA.S_mo_413591

theorem OMA.solution : type_of% @OMA.S_mo_413591.main := by
  intro C D _ _ fStar fSharp hAdj ι
  first
  | exact CategoryTheory.Adjunction.rightAdjoint_preservesLimitsOfShape hAdj
  | exact CategoryTheory.Adjunction.rightAdjoint_preservesLimitsOfShape hAdj (CategoryTheory.Discrete ι)
  | exact CategoryTheory.Adjunction.rightAdjoint_preservesLimitsOfShape (CategoryTheory.Discrete ι) hAdj
  | exact (CategoryTheory.Adjunction.rightAdjoint_preservesLimits hAdj).preservesLimitsOfShape
  | exact (CategoryTheory.Adjunction.rightAdjoint_preservesLimits hAdj).preservesLimitsOfShape (J := CategoryTheory.Discrete ι)
  | exact (CategoryTheory.Adjunction.rightAdjoint_preservesLimits hAdj).preservesLimitsOfShape (CategoryTheory.Discrete ι)
  | exact (CategoryTheory.Adjunction.rightAdjoint_preservesLimits hAdj) (CategoryTheory.Discrete ι)
  | exact hAdj.rightAdjoint_preservesLimitsOfShape
  | exact hAdj.rightAdjoint_preservesLimitsOfShape (CategoryTheory.Discrete ι)
