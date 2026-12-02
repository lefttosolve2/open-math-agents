import OMAStatements.S_mo_140252
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_140252.main :=
  fun _ _ _ _ hA => ⟨hA.eigenvalues, hA.charpoly_eq⟩
