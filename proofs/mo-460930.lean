import OMAStatements.S_mo_460930
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460930.main) := by
  rintro ⟨G, ⟨e⟩⟩
  have x : Multiset PEmpty := 0
  exact PEmpty.elim ((G.ε.app PEmpty) ((e.inv.app PEmpty) x))
