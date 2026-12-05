import OMAStatements.S_mo_179752
import Mathlib

/-!
A finite check: the Fox colouring system of the Whitehead link over `ℤ/3` has only the
constant colourings, while `ℤ/3` itself has more than one element.
-/

theorem OMA.solution : type_of% @OMA.S_mo_179752.main := by
  simp only [OMA.S_mo_179752.whitehead]
  decide
