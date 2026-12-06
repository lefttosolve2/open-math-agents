import OMAStatements.S_mo_41837
import Mathlib

open OMA.S_mo_41837 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_41837.main) := by
  intro h
  have h1 : ([1] : List ℕ).Perm (List.range' 1 1) := by decide
  have h2 : winningOpeningBid 1 [] 2 2 = true := by decide
  have := h 1 2 1 [] 2 h1 (le_refl 2) h2
  omega
