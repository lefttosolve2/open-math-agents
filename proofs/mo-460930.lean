import OMAStatements.S_mo_460930
import Mathlib

/-! The counit evaluated at the empty set cannot send the empty multiset to an element. -/

open CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460930.main) := by
  rintro ⟨G, ⟨e⟩⟩
  let x : G.obj Empty := (e.inv.app Empty) (0 : Multiset Empty)
  exact ((G.ε.app Empty) x).elim
