import OMAStatements.S_mo_460930
import Mathlib

open CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460930.main) := by
  rintro ⟨G, ⟨e⟩⟩
  exact (G.ε.app PEmpty (e.inv.app PEmpty (0 : Multiset PEmpty))).elim
