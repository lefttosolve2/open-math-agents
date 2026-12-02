import OMAStatements.S_mo_335693
import Mathlib

/-!
Proof of mo-335693. The unit group of a finite field is cyclic; Mathlib provides the instance for (ZMod p)ˣ.
-/

open OMA.S_mo_335693

theorem OMA.solution : type_of% @OMA.S_mo_335693.main := by
  intro p _
  infer_instance
