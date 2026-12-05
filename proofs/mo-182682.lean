import OMAStatements.S_mo_182682
import Mathlib

/-!
This is Rolle's theorem, available in Mathlib as exists_hasDerivAt_eq_zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_182682.main := by
  intro f f' a b hab hc hfab hd
  exact exists_hasDerivAt_eq_zero hab hc hfab hd
