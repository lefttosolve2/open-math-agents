import OMAStatements.S_mo_39936
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_39936.main := by
  intro C _ E IsLine p q h
  obtain ⟨e, he⟩ := h
  refine ⟨e, he, ?_⟩
  intro e' he'
  letI : Epi p.quotient := p.epi
  apply Iso.ext
  apply (cancel_epi p.quotient).1
  exact he'.trans he.symm
