import OMAStatements.S_mo_45610
import Mathlib

/-!
Schur's lemma for modules is in Mathlib as `LinearMap.bijective_or_eq_zero`:
a nonzero map has kernel bot and range top since both modules are simple.
-/

theorem OMA.solution : type_of% @OMA.S_mo_45610.main := by
  intro R M N _ _ _ _ _ _ _ f
  exact LinearMap.bijective_or_eq_zero f
