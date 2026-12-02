import OMAStatements.S_mo_322998
import Mathlib

/-!
A direct application of the corresponding Mathlib theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_322998.main := by
  exact fun _ _ _ _ _ _ f hf => LinearMap.bijective_of_ne_zero hf
