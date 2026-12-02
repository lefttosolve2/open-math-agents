import OMAStatements.S_mo_343853
import Mathlib

/-!
Proof of mo-343853. Ostrowski's theorem: Rat.AbsoluteValue.equiv_real_or_padic.
-/

open OMA.S_mo_343853

theorem OMA.solution : type_of% @OMA.S_mo_343853.main := by
  intro f hf
  exact Rat.AbsoluteValue.equiv_real_or_padic f hf
