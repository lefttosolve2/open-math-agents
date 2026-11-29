import OMAStatements.S_mo_408345
import Mathlib

open OMA.S_mo_408345

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_408345.main := by
  intro C D _ _ F U adj A A' B i f r
  rw [← adj.homEquiv_naturality_left_symm, (adj.homEquiv A B).symm.injective.eq_iff]
