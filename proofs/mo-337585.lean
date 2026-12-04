import OMAStatements.S_mo_337585
import Mathlib

open OMA.S_mo_337585


theorem OMA.solution : type_of% @OMA.S_mo_337585.main := by
  exact ⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩
