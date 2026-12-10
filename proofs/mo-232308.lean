import OMAStatements.S_mo_232308
import Mathlib

/-!
This is Euler's criterion (`ZMod.euler_criterion`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_232308.main :=
  fun p _ _ ha => ZMod.euler_criterion p ha
