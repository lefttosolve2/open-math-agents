import OMAStatements.S_mo_271912
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_271912.main := by
  intro a b c d t ht
  constructor
  · intro h
    rw [h]; field_simp; ring
  · intro h
    field_simp
    linear_combination h
