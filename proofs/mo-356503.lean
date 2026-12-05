import OMAStatements.S_mo_356503
import Mathlib

/-!
The closure of `P` under the given colimit shapes is assumed to be a reflective full subcategory
of `C`. A reflective subcategory has every shape of limits that the ambient category has, because
the inclusion is monadic and monadic functors create limits.
-/

theorem OMA.solution : type_of% @OMA.S_mo_356503.main := by
  intro C _ A B J K _ _ _ _ P _ _ s
  exact CategoryTheory.hasLimitsOfShape_of_reflective (OMA.S_mo_356503.completion K P).ι
