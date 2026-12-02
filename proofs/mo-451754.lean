import OMAStatements.S_mo_451754
import Mathlib

open OMA.S_mo_451754

theorem OMA.solution : type_of% @OMA.S_mo_451754.main := by
  intro K _ C A
  rw [Matrix.coe_units_inv]
  exact Matrix.charpoly_units_conj' C A