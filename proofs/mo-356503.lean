import OMAStatements.S_mo_356503
open OMA.S_mo_356503
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_356503.main := by
  intro C hC A B J K hJ hK hlim hcolim P hP hR s
  first
  | exact hasLimitsOfShape_of_reflective (completion K P).ι
  | exact hasLimitsOfShape_of_reflective (J s) (completion K P).ι
  | exact hasLimitsOfShape_of_reflective (completion K P).ι (J s)
  | exact Reflective.hasLimitsOfShape (completion K P).ι
  | exact Reflective.hasLimitsOfShape (J s) (completion K P).ι
  | exact Reflective.hasLimitsOfShape (completion K P).ι (J s)
  | infer_instance
