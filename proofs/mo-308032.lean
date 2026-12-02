import OMAStatements.S_mo_308032
import Mathlib

/-!
Mathlib's quadratic reciprocity for Legendre symbols.
-/

theorem OMA.solution : type_of% @OMA.S_mo_308032.main := by
  exact fun _ _ _ _ hp hq hpq => legendreSym.quadratic_reciprocity hp hq hpq
