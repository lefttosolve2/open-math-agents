import OMAStatements.S_mo_253707
import Mathlib

/-!
ZMod p is a finite field when p is prime, and the unit group of a finite
field is cyclic: Mathlib's instance gives it directly.
-/

theorem OMA.solution : type_of% @OMA.S_mo_253707.main := by
  intro p _
  infer_instance
