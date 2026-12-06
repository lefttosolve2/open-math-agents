import OMAStatements.S_mo_463244
import Mathlib

open OMA.S_mo_463244

theorem OMA.solution : type_of% @OMA.S_mo_463244.main := by
  intro D mem he φ hA
  obtain ⟨e, he⟩ := he
  obtain ⟨A, hfound, _⟩ := hA
  obtain ⟨y, _, hy⟩ := hfound e (fun y hy => (he y hy).elim)
  exact he y hy
